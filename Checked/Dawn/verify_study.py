"""Audit saved startup measurements and regenerate the Lean inputs offline.

Requires Python 3.10+ and Perl. This reads recorded audits and invokes no Lean
process. The Rapid confirmation run supplies the reference statements and proofs.
"""
import argparse
import csv
import json
from pathlib import Path
from statistics import median
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent))
# Leave the top-level name "study" available to Rapid's Scalar dependency.
from Dawn import study as m

b = m.b
reference = here.parent / "results/rapid/confirm.json"
methods = {"direct": "direct", "optimized": "optimized",
           "serialDirect": "direct", "serialOptimized": "optimized"}
empty_setup = dict(name="Proof", isModule=True, importArts={}, plugins=[], dynlibs=[], options={})


def csv_rows(d):
    yield ["measurement", "task", "pair", "order", "method", "wall_ns", "cpu_ns"]
    for i, r in enumerate(d["rows"]):
        yield ["build", r["task"], str(r["index"] + 1), str(i % len(m.arms) + 1),
               r["arm"], str(r["ns"]), str(r["cpu_ns"])]
    for i, r in enumerate(d["empty"]):
        yield ["empty", "Empty module", str(r["index"] + 1), str(i % 2 + 1),
               r["method"], str(r["ns"]), str(r["cpu_ns"])]


def check_programs(d, ref):
    assert set(m.arms) == set(methods)
    for field in ("code", "config", "audit"):
        assert set(d[field]) == set(m.tasks), field
        for k in m.tasks:
            assert set(d[field][k]) == set(methods), (field, k)
    for k in m.tasks:
        query = b.goal(k)
        for arm, source_arm in methods.items():
            code = d["code"][k][arm]
            assert code == m.generate(arm, query) == ref["code"][k][source_arm], (k, arm, "source")
            # The pipeline always supplies --setup, even for modules where
            # Rapid relied on the default lookup of a narrow set of imports.
            expected = ref["config"][k][source_arm]
            if expected is None and arm == source_arm:
                expected = empty_setup
            config = d["config"][k][arm]
            assert config == expected and (config is None or config["isModule"] is True), (k, arm, "setup")
            audit = d["audit"][k][arm]
            assert audit == ref["audit"][k][source_arm] == ref["audit"][k]["direct"], (k, arm, "audit")
            assert set(audit["types"]) == set(b.names(k)) and audit["replay"].strip() == "replaying Proof"


def check_run(r):
    for field in ("ns", "cpu_ns"):
        assert type(r[field]) is int and r[field] > 0, field
    assert type(r["index"]) is int and type(r["rc"]) is int and r["rc"] == 0
    assert isinstance(r["log"], str) and "error:" not in r["log"] and "sorry" not in r["log"]


def check_measurements(d):
    n = d["n"]
    assert len(d["rows"]) == n * len(m.tasks) * len(m.arms)
    plan = list(m.plan(n))
    for k in m.tasks:
        runs = [(i, order) for i, task, order in plan if task == k]
        assert [i for i, _ in runs] == list(range(n))
        for _, order in runs:
            assert sorted(order) == sorted(m.arms)
            assert set(order[:2]) in ({"direct", "optimized"}, {"serialDirect", "serialOptimized"})
        for a, c in (("direct", "optimized"), ("serialDirect", "serialOptimized"),
                     ("direct", "serialDirect")):
            assert sum(order.index(a) < order.index(c) for _, order in runs) == n // 2

    expected = ((i, k, arm) for i, k, order in plan for arm in order)
    for r, (i, k, arm) in zip(d["rows"], expected, strict=True):
        assert (r["index"], r["task"], r["arm"]) == (i, k, arm), (i, k, arm)
        check_run(r)
        code = d["code"][k][arm]
        assert r["code_hash"] == b.digest(code)
        products = r["products"]
        assert products["Proof.lean"] == len(code.encode())
        for ext in ("olean", "olean.private", "olean.server", "ir", "ir.sig"):
            size = products["Proof." + ext]
            assert type(size) is int and size > 0, (k, arm, i, ext)

    assert len(d["empty"]) == 2 * n
    for ix, r in enumerate(d["empty"]):
        i, j = divmod(ix, 2)
        assert r["index"] == i and r["method"] == ("serial", "pipeline")[(i + j) % 2]
        check_run(r)
        assert r["log"] == ""


def check_controls(d, ref):
    records = d["controls"]
    assert set(records) == {"changed-direct", "changed-cold", "reject-direct", "reject-cold"}
    seen = set()
    for name, source, names, valid in m.controls():
        assert name not in seen and valid == name.startswith("changed-")
        seen.add(name)
        r = records[name]
        old = ref["controls"][name]
        assert r["code_hash"] == b.digest(source) == old["code_hash"], name
        assert type(r["rc"]) is int and r["rc"] == (0 if valid else 1)
        log = r["log"]
        assert isinstance(log, str) and "sorry" not in log
        assert r["audit"] == old["audit"], name
        if valid:
            assert "error:" not in log and set(r["audit"]["types"]) == set(names)
            assert r["audit"]["replay"].strip() == "replaying Proof"
        else:
            assert r["audit"] is None and log.count("error:") == 1
            assert "Lean exited 1" in log.splitlines(), name
            if name == "reject-direct":
                assert "trojanFalse 42 = true" in log and "is false" in log
            else:
                assert "Type mismatch" in log and "Eq (trojanFalse 42) true" in log
    assert seen == set(records)
    assert records["changed-direct"]["audit"] == records["changed-cold"]["audit"]


def report(d):
    n = d["n"]
    print(d["lean"].strip(), d["platform"])
    print("Stock Lean first clean build times (ms). Speedups divide direct by optimized.")
    print("Task         Direct  Optimized   First   Median    Wins   Over 3x   Serial median speedup")
    print_rows = []
    for k in m.tasks:
        rows = {a: [r for r in d["rows"] if r["task"] == k and r["arm"] == a] for a in methods}
        wall = {a: [r["ns"] for r in group] for a, group in rows.items()}
        med = {a: median(v) for a, v in wall.items()}
        cpu = {a: median(r["cpu_ns"] for r in group) for a, group in rows.items()}
        x, y = wall["direct"], wall["optimized"]
        wins = sum(u > v for u, v in zip(x, y, strict=True))
        above = sum(u > 3 * v for u, v in zip(x, y, strict=True))
        print(f"{k:10} {x[0]/1e6:8.3f} {y[0]/1e6:10.3f} {x[0]/y[0]:6.3f}x "
              f"{median(x)/median(y):7.3f}x {wins:3}/{n} {above:5}/{n} "
              f"{med['serialDirect']/med['serialOptimized']:12.3f}x")
        print_rows.append((k, med, cpu))
    print("Serial / pipeline, ratio of median times for identical source")
    print("Task       Direct wall  Optimized wall  Direct CPU  Optimized CPU")
    for k, wall, cpu in print_rows:
        print(f"{k:10} {wall['serialDirect']/wall['direct']:10.4f}x "
              f"{wall['serialOptimized']/wall['optimized']:14.4f}x "
              f"{cpu['serialDirect']/cpu['direct']:10.4f}x "
              f"{cpu['serialOptimized']/cpu['optimized']:13.4f}x")
    for method in ("serial", "pipeline"):
        group = [r for r in d["empty"] if r["method"] == method]
        wall, cpu = (median(r[f] for r in group) / 1e6 for f in ("ns", "cpu_ns"))
        print(f"Empty module median, {method}: {wall:.3f} ms wall, {cpu:.3f} ms CPU")


def verify(d):
    if not __debug__:
        raise RuntimeError("Use a Python interpreter with assertions enabled.")
    ref = json.loads(reference.read_text())
    assert d["sources"] == m.hashes() and ref["sources"] == m.rapid.hashes()
    assert d["lean"] == ref["lean"] and d["platform"].startswith("Linux-")
    assert type(d["n"]) is int and d["n"] >= 2 and d["n"] % 2 == 0
    check_measurements(d)
    check_programs(d, ref)
    check_controls(d, ref)
    print("Verified source equality, setup, recorded audits, controls, run order and measurements.")
    report(d)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", type=Path)
    parser.add_argument("csv", type=Path, nargs="?")
    args = parser.parse_args()
    data = json.loads(args.record.read_text())
    verify(data)
    if args.csv is not None:
        with args.csv.open(newline="") as f:
            assert list(csv.reader(f)) == list(csv_rows(data)), "CSV differs from the measurements"
        print("CSV matches all measurements.")
