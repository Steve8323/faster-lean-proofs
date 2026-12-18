"""Small independent Lean tests of the generated rules, including rejection cases."""
from pathlib import Path
import fcntl
import os
import shutil
import subprocess
import tempfile

from bundle import generate
from check import base

definitions = """namespace Inventory
structure Pair where
  left : UInt32
  right : UInt32

private def display (v : UInt32) : String := Id.run do
  let alphabet : Array Char := #['A','B','C','D']
  let mut out := ""
  for i in [:2] do
    out := out.push alphabet[(v.toNat + i) % 4]!
  return out

def Pair.label (pair : Pair) : String :=
  display pair.left ++ display pair.right

def totals (payload : ByteArray) : Pair := Id.run do
  let rounds := payload.size
  let mut data := Array.replicate 4 (0 : UInt32)
  let mut first : UInt32 := 0
  let mut last : UInt32 := 1
  for step in [:rounds] do
    for j in [:4] do
      data := data.set! j (data[j-1]! + (payload.get! step).toUInt32)
    let mut x := first
    let mut y := last
    for i in [:4] do
      x := x + data[i]!
      y := y + x
    first := x
    last := y
  return {left := first, right := last}

def summary (s : String) := (totals s.toUTF8).label

def verify :=
  summary "A" == "CDBC" && summary "B" == "ABBC" &&
  summary "" == "ABBC" && summary "AB" == "CDDA"

end Inventory
"""
# At byte b, slot zero contributes its previous value to all four writes.
# With old slot zero c, add 4*c + 10*b to x and 4*x_old + 10*c + 20*b to y.
query="""open Inventory
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
theorem labels : verify = true := by decide +kernel
#print axioms labels
"""

def main():
    if not __debug__: raise SystemExit('Assertions are required.')
    lean=shutil.which('lean')
    assert lean and 'version 4.36.0,' in subprocess.check_output([lean,'--version'], text=True)
    (base/'.build').mkdir(exist_ok=True)
    deps=None
    for method in ('direct','cold'):
        for wrong in (False,True):
            ds=definitions.replace('CDBC','CDAC',1) if wrong else definitions
            code=generate([ds],query.split("#print")[0] if wrong else query,method)
            if method=='cold':
                for token in ('Checked.Tuple2.lower','Checked.Translate','Checked.Format','packedUpdate'):
                    assert token in code,token
            with tempfile.TemporaryDirectory() as tmp, (base/'.build/lock').open('a+') as lock:
                fcntl.flock(lock,fcntl.LOCK_EX)
                d=Path(tmp)
                (d/'Example.lean').write_text(code)
                r=subprocess.run([lean,'-j1','-M510','-DElab.async=false','-o','Example.olean','Example.lean'],
                    cwd=d,env=dict(os.environ,LEAN_PATH=tmp,LEAN_NUM_THREADS='1',LEAN_IMPORT_WORKERS='1'),
                    text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
                assert ('sorry' not in r.stdout and 'excessive' not in r.stdout),r.stdout[:730]
                if wrong:
                    assert r.returncode and 'error:' in r.stdout and not (d/'Example.olean').exists(),r.stdout[:700]
                    print(method,'rejected incorrect character')
                else:
                    assert r.returncode==0 and (d/'Example.olean').exists(),r.stdout[:700]
                    ax=next(l for l in r.stdout.splitlines() if l.startswith("'labels'"))
                    if deps is None: deps=ax
                    assert ax==deps
                    print(method,ax)
if __name__=='__main__': main()
