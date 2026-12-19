"""Offline negative tests for saved serial and pipelined Lean builds."""
import argparse
import contextlib
import copy
import io
import json
from pathlib import Path

import verify_study

here = Path(__file__).resolve().parent


def replace_source(d, arm):
    # Keep sizes and row hashes consistent. Source regeneration must still catch it.
    source = d["code"]["Tree"][arm].replace("theorem measured", "theorem measureX")
    d["code"]["Tree"][arm] = source
    for row in d["rows"]:
        if row["task"] == "Tree" and row["arm"] == arm:
            row["code_hash"] = verify_study.b.digest(source)


def test(record):
    if not __debug__:
        raise RuntimeError("Use a Python interpreter with assertions enabled.")
    # Require an intact record to pass before checking corrupt copies.
    with contextlib.redirect_stdout(io.StringIO()):
        verify_study.verify(record)
    cases = {
        "generator fingerprint": lambda d: d["sources"].update({"Checked/Dawn/emit.pl": ""}),
        "changed stock Lean version": lambda d: d.update(lean="other"),
        "rewritten pipelined input": lambda d: replace_source(d, "optimized"),
        "rewritten serial input": lambda d: replace_source(d, "serialDirect"),
        "build order": lambda d: d["rows"].insert(1, d["rows"].pop(0)),
        "missing repetition": lambda d: d["rows"].pop(),
        "duplicate method": lambda d: d["rows"][1].update(arm=d["rows"][0]["arm"]),
        "failed build": lambda d: d["rows"][0].update(rc=1),
        "zero wall time": lambda d: d["rows"][0].update(ns=0),
        "invalid CPU time": lambda d: d["rows"][0].update(cpu_ns=-1),
        "missing compiled module": lambda d: d["rows"][0]["products"].update({"Proof.olean": 0}),
        "build source hash": lambda d: d["rows"][0].update(code_hash=""),
        "empty module order": lambda d: d["empty"].insert(1, d["empty"].pop(0)),
        "missing startup pair": lambda d: d["empty"].pop(),
        "startup CPU time": lambda d: d["empty"][0].update(cpu_ns=0),
        "startup crash": lambda d: d["empty"][0].update(rc=-11),
        "pipeline without setup": lambda d: d["config"]["Tree"].update(direct=None),
        "changed narrow setup": lambda d: d["config"]["GCD"]["optimized"].update(plugins=["other"]),
        "wrong serial setup": lambda d: d["config"]["CRC-32"].update(serialOptimized=None),
        "changed serial axiom list": lambda d: d["audit"]["Override"]["serialDirect"].update(log="changed"),
        "changed statement": lambda d: d["audit"]["Tree"]["optimized"]["types"].update(
            {"Item2.measured": "Lean.Expr.app X"}),
        "missing pipelined replay": lambda d: d["audit"]["Combined"]["direct"].update(replay=""),
        "changed input source": lambda d: d["controls"]["changed-direct"].update(code_hash=""),
        "changed input audit": lambda d: d["controls"]["changed-cold"]["audit"].update(replay=""),
        "accepted false override": lambda d: d["controls"]["reject-cold"].update(rc=0),
        "unrelated rejection": lambda d: d["controls"]["reject-direct"].update(
            log="error: syntax\nLean exited 1\n"),
        "missing wrapper failure": lambda d: d["controls"]["reject-cold"].update(
            log=d["controls"]["reject-cold"]["log"].replace("Lean exited 1", "")),
        "omitted control": lambda d: d["controls"].pop("reject-direct"),
    }
    for label, mutate in cases.items():
        copy_of_record = copy.deepcopy(record)
        mutate(copy_of_record)
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                verify_study.verify(copy_of_record)
        except AssertionError:
            print("Rejected mutation:", label)
        else:
            raise AssertionError(f"Accepted changed record for {label}")
    print(f"Rejected all {len(cases)} mutations.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", type=Path, nargs="?", default=here.parent / "results/dawn/study.json")
    test(json.loads(parser.parse_args().record.read_text()))
