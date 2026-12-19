"""Negative tests on copies of the saved Rapid records. No Lean process."""
import argparse
import contextlib
import copy
import io
import json
from pathlib import Path

import verify_rapid

here = Path(__file__).resolve().parent


def test(record):
    if not __debug__:
        raise RuntimeError("Use a Python interpreter with assertions enabled.")
    # A broken input or a mismatched checkout must fail before the negative cases.
    with contextlib.redirect_stdout(io.StringIO()):
        verify_rapid.verify(record)

    cases = {
        "compiler fingerprint": lambda d: d["sources"].update({"Checked/Rapid/bench.py": ""}),
        "changed direct source": lambda d: d["code"]["CRC-32"].update(direct=""),
        "changed previous source": lambda d: d["code"]["Tree"].update(previous=""),
        "changed optimized source": lambda d: d["code"]["Adder"].update(optimized=""),
        "import setup": lambda d: d["config"]["CRC-32"]["direct"].update(plugins=["unexpected"]),
        "compiled statement": lambda d: d["audit"]["SHA-256"]["optimized"]["types"].update(
            {"Item1.measured": "Lean.Expr.app X"}),
        "axiom list": lambda d: d["audit"]["Override"]["optimized"].update(log="changed"),
        "missing replay": lambda d: d["audit"]["Combined"]["previous"].update(replay=""),
        "first-build order": lambda d: d["rows"].insert(1, d["rows"].pop(0)),
        "incomplete repetition": lambda d: d["rows"].pop(),
        "zero build time": lambda d: d["rows"][0].update(ns=0),
        "crashed build": lambda d: d["rows"][0].update(rc=-11),
        "build source hash": lambda d: d["rows"][0].update(code_hash=""),
        "empty module output": lambda d: d["rows"][0]["products"].update({"Proof.olean": 0}),
        "missing startup time": lambda d: d["empty"].pop(),
        "definitions probe": lambda d: d["definitions"][0].update(code_hash=""),
        "original definitions control": lambda d: d["controls"]["original"].update(code_hash=""),
        "changed input replay": lambda d: d["controls"]["changed-cold"]["audit"].update(replay=""),
        "false override accepted": lambda d: d["controls"]["reject-cold"].update(rc=0),
        "unrelated error": lambda d: d["controls"]["rejection"].update(log="error: syntax"),
        "changed multiplication accepted": lambda d: d["equivalence"]["wrong-operation"].update(rc=0),
        "missing open equality": lambda d: d["fix"].pop("original"),
        "modified recursive function": lambda d: d["fix"]["changed"].update(code_hash=""),
        "swapped recursive state accepted": lambda d: d["fix"]["wrong-changed"].update(rc=0),
    }
    for name, mutate in cases.items():
        modified = copy.deepcopy(record)
        mutate(modified)
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                verify_rapid.verify(modified)
        except AssertionError:
            print("Rejected mutation:", name)
        else:
            raise AssertionError(f"Accepted modified record for {name}")
    print(f"Rejected all {len(cases)} mutations.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", type=Path, nargs="?", default=here.parent / "results/rapid/confirm.json")
    test(json.loads(parser.parse_args().record.read_text()))
