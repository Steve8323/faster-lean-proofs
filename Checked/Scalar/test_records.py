"""Offline negative tests for the arithmetic evidence verifier. No Lean process."""
import contextlib
import copy
import io
import json
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
import audit_release


def test(record):
    if not __debug__:
        raise RuntimeError("Use a Python interpreter with assertions enabled.")
    with contextlib.redirect_stdout(io.StringIO()):
        audit_release.verify(record)

    cases = {
        "incorrect computation accepted": lambda x: x["equivalence"]["wrong-operation"].update(rc=0),
        "missing function check": lambda x: x["equivalence"]["Mersenne-fast"]["audit"]["types"].update(eq_modPow=""),
        "changed expression": lambda x: x["equivalence"]["fold-fast"].update(hash=""),
        "first-build order": lambda x: x["rows"][0].update(index=1),
        "incomplete repetition": lambda x: x["rows"].pop(),
        "missing product": lambda x: x["rows"][1]["products"].update({"Proof.olean": 0}),
        "absent launch cost": lambda x: x["launcher"].update(ns=0),
        "import setup": lambda x: x["config"]["Adder"]["direct"].update(plugins=["unexpected"]),
        "definitions": lambda x: x["definitions"][0].update(code_hash="changed"),
        "compiled statement": lambda x: x["audit"]["SHA-256"]["optimized"]["types"].update({"Item1.measured": "Lean.Expr.app X"}),
        "axiom list": lambda x: x["audit"]["Override"]["direct"].update(log="changed"),
        "missing replay": lambda x: x["audit"]["Combined"]["stockOptimized"].update(replay=""),
        "source mismatch": lambda x: x["code"]["Mersenne"].update(optimized=""),
        "crashed control": lambda x: x["controls"]["custom-rejection"].update(rc=-11),
        "false override accepted": lambda x: x["controls"]["stock-reject-cold"].update(rc=0),
    }
    for name, change in cases.items():
        modified = copy.deepcopy(record)
        change(modified)
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                audit_release.verify(modified)
        except AssertionError:
            print("Rejected mutation:", name)
        else:
            raise AssertionError(f"Accepted changed record for {name}")


if __name__ == "__main__":
    test(json.loads((here.parent/"results/scalar/trial.json").read_text()))
