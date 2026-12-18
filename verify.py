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
    assert {"builds.csv", "verify.py", "Checked/Margin/bundle.py"} <= seen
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


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    if sys.version_info < (3, 10):
        raise SystemExit("Python 3.10 or newer is required.")
    check_manifest()
    for script in ("compare", "test_source", "test_checks"):
        subprocess.run([sys.executable, "-B", f"Margin/{script}.py"], cwd=CHECKED, check=True)
    check_tables()
    print("Saved measurements and proof records verified. No new Lean process was run.")


if __name__ == "__main__":
    main()
