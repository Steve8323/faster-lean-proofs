"""Untimed checks on new inputs, separate from the seven performance benchmarks."""
import argparse
import json
from pathlib import Path
import tempfile

import bench

b = bench.b


def adder(width, shift):
    # Build a fresh circuit, including a non-power-of-two width.
    stages = ["  let g0 := a &&& b", "  let p0 := a ^^^ b"]
    i = 0
    while 2**i < width:
        distance = 2**i
        stages.append(f"  let g{i+1} := g{i} ||| (p{i} &&& (g{i} <<< {distance}))")
        if distance * 2 < width:
            stages.append(f"  let p{i+1} := p{i} &&& (p{i} <<< {distance})")
        i += 1
    body = "\n".join(stages)
    return f"""namespace Sample
def combine (a b : BitVec {width}) : BitVec {width} :=
{body}
  p0 ^^^ (g{i} <<< {shift})

def compareWords (n : Nat) : Bool := Id.run do
  let mut x : BitVec {width} := 1#{width}
  let mut y : BitVec {width} := 1#{width}
  for _ in [:n] do
    if combine x y != x + y then
      return false
    x := x + 3#{width}
    y := y ^^^ x
  return true
end Sample
"""


def cases():
    goal = "open Sample\ntheorem result : compareWords 11 = true := by decide +kernel\n"
    for width in (8, 13, 32):
        yield f"width-{width}", [adder(width, 1)], goal, ["result"], True
    # The first pair is 1 + 1. The wrong shift produces 4 in place of 2.
    yield "wrong-carry", [adder(13, 2)], goal, ["result"], False
    defs = [s.replace("1103515245", "5").replace("12345)", "7)").replace("65536", "17")
            .replace("1337", "9").replace("99999", "23").replace("checkBst 300", "checkBst 43")
            for s in b.inputs]
    yield "different-tree", defs, b.goal("Tree"), b.names("Tree"), True


def sources():
    for label, defs, query, names, valid in cases():
        for method in ("direct", "optimized"):
            code = bench.generate(method, query, defs)
            if label == "different-tree":
                assert "checkBst 43" in code and "build n 9" in code and "% 17" in code
                if method == "optimized":
                    assert "theorem universal" in code and "17 ≤ missing" in code
            elif method == "optimized":
                assert "theorem incoming" in code and "theorem invariant" in code
            yield label, method, code, names, valid
            if not valid and method == "direct":
                # A failed tactic alone does not establish falsity. Check
                # the actual output and a concrete counterexample as well.
                witness = query.replace("= true", "= false") + (
                    "theorem counterexample : combine 1 1 = 4 := by decide +kernel\n")
                good = bench.generate("direct", witness, defs)
                assert good.split("theorem result")[0] == code.split("theorem result")[0]
                yield "counterexample", "direct", good, ["result", "counterexample"], True


def run(path):
    root = bench.old.install.configure()
    results = {}
    for label, method, code, names, valid in sources():
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            (d / "Proof.lean").write_text(code)
            rc, _, log = b.timed([root / "bin/lean", *b.flags], d)
            print(label, method, rc, log[:250], flush=True)
            assert rc == (0 if valid else 1) and "sorry" not in log
            assert (d / "Proof.olean").is_file() == valid
            results.setdefault(label, {})[method] = dict(
                code_hash=b.digest(code), rc=rc, log=log, audit=b.audit(d, names) if valid else None)
    path.write_text(json.dumps(results, indent=2) + "\n")


def verify(path):
    from verify_rapid import scalar
    results = json.loads(path.read_text())
    expected = set()
    for label, method, code, names, valid in sources():
        expected.add(label)
        methods = {"direct"} if label == "counterexample" else {"direct", "optimized"}
        assert set(results[label]) == methods
        row = results[label][method]
        assert row["code_hash"] == b.digest(code)
        assert row["rc"] == (0 if valid else 1) and "sorry" not in row["log"]
        if valid:
            assert "error:" not in row["log"]
            scalar.prior.audit(row["audit"], names)
            assert row["audit"] == results[label]["direct"]["audit"]
        else:
            assert "error:" in row["log"] and row["audit"] is None
            if method == "direct":
                assert "Tactic `decide` failed to reduce" in row["log"] and "compareWords 11 = true" in row["log"]
            else:
                assert "Type mismatch" in row["log"] and "Prefix.Summary.finish" in row["log"]
                assert "Sample.combine x y = x + y" in row["log"]
    assert set(results) == expected
    print("Verified three alternate widths, a different tree, both carry rejections and the counterexample.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("record", type=Path)
    p.add_argument("--run", action="store_true")
    args = p.parse_args()
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    if args.run:
        if args.record.exists():
            raise FileExistsError(args.record)
        run(args.record)
    verify(args.record)
