"""Replay the two Boolean tests in isolation. Run from Checked with Lean 4.36.0 on PATH."""
from pathlib import Path
import os, subprocess, sys, tempfile
sys.path.insert(0, str(Path("Margin").resolve()))
from mini import compile_bool

def main():
    if not __debug__:
        raise RuntimeError("Use Python without -O.")
    version = subprocess.check_output(["lean", "--version"], text=True)
    assert "version 4.36.0," in version
    print(version.strip())
    src = Path("Control.lean").read_text()
    goal = Path("DirectSeven.lean").read_text()
    goal = goal[goal.index("namespace Item6"):]
    for arm in ("direct", "cold"):
        for answer in ("false", "true"):
            query = goal.replace("42 = false", "42 = "+answer)
            with tempfile.TemporaryDirectory() as directory:
                here = Path(directory)
                code = compile_bool(arm, [src], query)
                (here/"Check.lean").write_text(code)
                result = subprocess.run(["lean","-M384","-j1","-DElab.async=false","-o","Check.olean","Check.lean"],
                    cwd=here, env=dict(os.environ, LEAN_PATH=directory, LEAN_NUM_THREADS="1"),
                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,timeout=30)
                print(arm, answer, result.returncode, result.stdout.strip())
                assert ("42 = "+answer+" :=") in code
                assert "sorry" not in result.stdout and "excessive" not in result.stdout
                assert (here/"Check.olean").exists() == (answer=="false")
                if answer=="false":
                    assert result.returncode==0
                else:
                    assert result.returncode!=0 and "error:" in result.stdout and "trojanFalse" in result.stdout

if __name__=="__main__": main()
