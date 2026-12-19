"""Check the released files and measurements without installing Lean or using the network."""
import csv
import hashlib
import json
from pathlib import Path
from statistics import median
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CHECKED = ROOT / "Checked"
RUNS = CHECKED / "results" / "margin"
GOALS = ["CRC-32", "SHA-256", "Tree", "Adder", "Mersenne", "GCD", "Override"]


def check_manifest():
    lines = (ROOT / "SHA256SUMS").read_text().splitlines()
    seen = set()
    for line in lines:
        expected, name = line.split("  ", 1)
        path = (ROOT / name).resolve()
        assert path.is_relative_to(ROOT) and path.is_file(), name
        assert name not in seen, name
        seen.add(name)
        actual = hashlib.sha256(path.read_bytes()).hexdigest()
        assert actual == expected, f"SHA-256 mismatch for {name}"
    assert {"dawn.csv", "Checked/results/dawn/study.json", "Checked/results/dawn/pilot.json",
            "Checked/Dawn/verify_study.py", "Checked/Dawn/build.sh", "Checked/Dawn/pipeline.pl",
            "Checked/Dawn/verify_pilot.py", "Checked/Dawn/test_records.py", "Checked/Dawn/test_discovery.py",
            "Checked/Rapid/crosscheck.py", "Checked/results/rapid/crosscheck.json",
            "rapid.csv", "Checked/results/rapid/confirm.json", "generated/rapid-optimized.lean",
            "Checked/Rapid/verify_rapid.py", "Checked/Rapid/test_records.py", "Checked/Rapid/build.sh",
            "repeatability.csv", "Checked/results/scalar/variation.json", "scalar.csv", "Checked/results/scalar/trial.json", "Checked/results/scalar/check.json", "launcher.csv", "Checked/results/launch/trial.json", "Checked/results/launch/crash.json", "start.csv", "Checked/results/start/study.json", "focus.csv", "Checked/results/focus/confirmed.json", "builds.csv", "standalone.csv", "verify.py", "Checked/Margin/bundle.py",
            "Checked/Margin/single_builds.py", "Checked/Margin/check_single_builds.py",
            "Checked/results/margin/standalone.json"} <= seen
    print(f"Verified {len(seen)} file hashes.", flush=True)


def check_tables():
    with (ROOT / "builds.csv").open(newline="") as f:
        actual = list(csv.reader(f))
    expected = [["environment", "pair", "build_order", "method", "wall_ms",
                 *[goal + "_ms" for goal in GOALS], "other_ms"]]
    ratios = []
    for name, folder in [("installed", RUNS / "installed"), ("image", RUNS)]:
        suite = json.loads((folder / "suite.json").read_text())
        assert suite["n"] == 10
        for arm, source in suite["code"].items():
            assert (ROOT / "generated" / f"{arm}.lean").read_text() == source, arm
        rows = [r for r in suite["rows"] if r["arm"] in ("direct", "cold")]
        assert len(rows) == 20
        for i, row in enumerate(rows):
            assert row["index"] == i // 2 and len(row["times"]) == len(GOALS)
            method = "optimized" if row["arm"] == "cold" else "direct"
            other = round(row["ms"] - sum(row["times"]), 6)
            expected.append(list(map(str, [name, i // 2 + 1, i % 2 + 1, method,
                                           row["ms"], *row["times"], other])))
        direct, cold = ([r for r in rows if r["arm"] == arm] for arm in ("direct", "cold"))
        a, b = ([r["ms"] for r in group] for group in (direct, cold))
        ratios.extend(x / y for x, y in zip(a, b, strict=True))
        print(f"{name} medians: {median(a):.3f} / {median(b):.3f} ms = {median(a)/median(b):.4f}x")
        for label, group in (("direct", direct), ("optimized", cold)):
            wall = sum(r["ms"] for r in group)
            hashes = sum(sum(r["times"][:2]) for r in group)
            commands = sum(sum(r["times"]) for r in group)
            print(f"  {label}: CRC and SHA {hashes/wall:.2%}, all commands {commands/wall:.2%}")
    assert actual == expected, "builds.csv differs from the paired records"
    print(f"All 40 CSV rows match. {sum(x >= 3 for x in ratios)}/{len(ratios)} pairs reached 3x.")


def check_standalone():
    subprocess.run([sys.executable, "-B", "Margin/check_single_builds.py"], cwd=CHECKED, check=True)
    data = json.loads((RUNS / "standalone.json").read_text())
    labels = dict(zip(GOALS, ["CRC-32", "SHA-256", "Binary tree", "64-bit adder",
                              "Mersenne", "GCD", "Override"], strict=True))
    with (ROOT / "standalone.csv").open(newline="") as f:
        rows = list(csv.reader(f))
    expected = [["task", "pair", "build_order", "method", "wall_ms", "command_ms"]]
    for i, r in enumerate(data["rows"]):
        method = {"cold": "optimized", "direct": "direct"}[r["arm"]]
        expected.append([labels[r["task"]], str(r["index"] + 1), str(i % 2 + 1),
                         method, str(r["ms"]), str(r["times"][0])])
    assert len(rows) == 141 and rows == expected, "standalone.csv differs from the paired records"
    print("All 140 standalone CSV rows match.")


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    if sys.version_info < (3, 10):
        raise SystemExit("Python 3.10 or newer is required.")
    check_manifest()
    print("Previous release (v0.2.0)", flush=True)
    for script in ("compare", "test_source", "test_checks"):
        subprocess.run([sys.executable, "-B", f"Margin/{script}.py"], cwd=CHECKED, check=True)
    check_tables()
    check_standalone()
    print("Previous release (v0.3.0)", flush=True)
    subprocess.run([sys.executable, "-B", "Focus/verify.py", "results/focus/confirmed.json",
                    "../focus.csv"], cwd=CHECKED, check=True)
    print("Separate startup diagnostic", flush=True)
    subprocess.run([sys.executable, "-B", "Diagnostics/startup.py", "results/focus/startup.json",
                    "results/focus/confirmed.json"], cwd=CHECKED, check=True)
    current = json.loads((CHECKED / "results/focus/confirmed.json").read_text())
    assert current["n"] == 10
    for arm in ("direct", "cold"):
        assert (ROOT / "generated" / f"focus-{arm}.lean").read_text() == current["code"]["Combined"][arm]
    print("Previous release (v0.4.0)", flush=True)
    subprocess.run([sys.executable, "-B", "Start/verify.py", "results/start/study.json",
                    "../start.csv"], cwd=CHECKED, check=True)
    study = json.loads((CHECKED / "results/start/study.json").read_text())
    assert study["n"] == 10
    for arm in ("direct", "cold"):
        assert (ROOT / "generated" / f"start-{arm}.lean").read_text() == study["code"]["Combined"][arm]
    print("Previous release (v0.5.0)", flush=True)
    subprocess.run([sys.executable, "-B", "Launcher/audit_release.py", "results/launch/trial.json",
                    "../launcher.csv"], cwd=CHECKED, check=True)
    trial = json.loads((CHECKED / "results/launch/trial.json").read_text())
    assert trial["n"] == 10
    for arm in ("direct", "optimized"):
        assert (ROOT / "generated" / f"launcher-{arm}.lean").read_text() == trial["code"]["Combined"][arm]
    crash = json.loads((CHECKED / "results/launch/crash.json").read_text())
    for task in ("Tree", "SHA-256", "Combined"):
        assert crash["Original"][task][0] == -11
        assert crash["ElabFull"][task][0] == 0
        if task == "Tree":
            assert crash["Grind"][task][0] == 0
        else:
            assert crash["Grind"][task][0] == 1 and "Tactic.rwa" in crash["Grind"][task][2]
    print("Historical crash comparison matches the recorded failure sequence.")
    print("Previous release (v0.6.1, measurements from v0.6.0)", flush=True)
    subprocess.run([sys.executable, "-B", "Scalar/test_rules.py"], cwd=CHECKED, check=True)
    subprocess.run([sys.executable, "-B", "Scalar/audit_release.py", "results/scalar/trial.json",
                    "../scalar.csv"], cwd=CHECKED, check=True)
    scalar = json.loads((CHECKED / "results/scalar/trial.json").read_text())
    assert scalar["n"] == 10
    for arm in ("direct", "optimized"):
        assert (ROOT / "generated" / f"scalar-{arm}.lean").read_text() == scalar["code"]["Combined"][arm]
    for task in scalar["code"]:
        assert trial["code"][task]["direct"] == scalar["code"][task]["direct"]
    print("Every direct source agrees with v0.5.0.")
    subprocess.run([sys.executable, "-B", "Scalar/variation.py", "results/scalar/variation.json",
                    "results/scalar/trial.json"], cwd=CHECKED, check=True)
    variation = json.loads((CHECKED / "results/scalar/variation.json").read_text())
    with (ROOT / "repeatability.csv").open(newline="") as f:
        rows = list(csv.reader(f))
    expected = [["order", "task", "launcher", "group", "method", "wall_ns", "cpu_us",
                 "voluntary_switches", "involuntary_switches"]]
    for j, row in enumerate(variation["rows"]):
        expected.append(list(map(str, [j + 1, row["task"], row["launcher"], row["index"] + 1,
                          row["method"], row["ns"], row["cpu_us"], row["voluntary"], row["involuntary"]])))
    assert rows == expected
    print("All 432 repeatability records match the CSV.")
    print("Stock Lean with revised proof rules (v0.7.0)", flush=True)
    subprocess.run([sys.executable, "-B", "Rapid/verify_rapid.py", "results/rapid/confirm.json",
                    "../rapid.csv"], cwd=CHECKED, check=True)
    subprocess.run([sys.executable, "-B", "Rapid/crosscheck.py", "results/rapid/crosscheck.json"],
                   cwd=CHECKED, check=True)
    rapid = json.loads((CHECKED / "results/rapid/confirm.json").read_text())
    assert rapid["n"] == 10
    assert (ROOT / "generated/rapid-optimized.lean").read_text() == rapid["code"]["Combined"]["optimized"]
    print("Stock Lean startup and complete shell builds (v0.8.0)", flush=True)
    subprocess.run([sys.executable, "-B", "Dawn/verify_pilot.py", "results/dawn/pilot.json"],
                   cwd=CHECKED, check=True)
    subprocess.run([sys.executable, "-B", "Dawn/verify_study.py", "results/dawn/study.json",
                    "../dawn.csv"], cwd=CHECKED, check=True)
    dawn = json.loads((CHECKED / "results/dawn/study.json").read_text())
    assert dawn["n"] == 10
    for arm in ("direct", "optimized"):
        assert dawn["code"]["Combined"][arm] == rapid["code"]["Combined"][arm]
    print("Saved measurements and proof records verified. No new Lean process was run.")


if __name__ == "__main__":
    main()
