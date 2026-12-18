from mini_audit import audit
from pilot import *
from bundle import generate
from pathlib import Path
example="""namespace DemoCold

def multiples (n : Nat) : UInt32 := Id.run do
  let mut a : UInt32 := 1
  for _ in [:n] do
    a := a * 3
  return a

def advance (n : Nat) : UInt32 := Id.run do
  let mut a := Array.replicate n (0 : UInt32)
  for i in [:n] do
    a := a.set! i (a[i-1]! + 1)
  return a[n-1]!

def common (x y : Nat) : Nat :=
  if _h : y = 0 then x else common y (x % y)
termination_by y
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

def agrees (x : Nat) := x + x == 2 * x

def scatter (n : Nat) : UInt32 := Id.run do
  let mut a := Array.replicate n (0 : UInt32)
  for i in [:n+2] do
    a := a.set! (n-i) (a[n+1-i]! + 1)
  return a[0]!

end DemoCold
"""
query="""import ColdExamples
open DemoCold
set_option linter.unusedSimpArgs false
theorem word : multiples 7 = 2187 := by decide +kernel
theorem empty : advance 0 = 0 := by decide +kernel
theorem read : advance 19 = 19 := by decide +kernel
theorem divides : common (3 ^ 5) 27 = 27 := by decide +kernel
theorem equal : agrees 123 = true := by decide +kernel
theorem reverse : scatter 8 = 9 := by decide +kernel
"""
names=['word','empty','read','divides','equal','reverse']
o={'defs':example,'query':query,'rows':[],'src':Path(__file__).read_text()}
for arm in ['cold','direct','negative','reverse_direct','reverse_cold']:
    with tempfile.TemporaryDirectory(dir=D) as tmp:
        p=Path(tmp)
        q=query.replace('advance 19 = 19','advance 19 = 18') if arm=='negative' else query
        if arm.startswith('reverse_'): q=query.replace('scatter 8 = 9','scatter 8 = 8')
        code=generate([example],q,'direct' if arm.endswith('direct') else 'cold')
        (p/'Proof.lean').write_text(code)
        r=sp.run(['lean','-j1','-M4800','-DElab.async=false','-o','Proof.olean','Proof.lean'],cwd=p,env=dict(os.environ,LEAN_PATH=tmp),capture_output=True,text=True)
        row=dict(arm=arm,rc=r.returncode,log=r.stdout+r.stderr,hash=hashlib.sha256(code.encode()).hexdigest())
        print(arm,r.returncode,row['log'][:420],flush=True)
        if arm not in ['direct','cold']:
            assert r.returncode and 'error:' in row['log'] and not (p/'Proof.olean').exists()
        else:
            assert r.returncode==0 and 'sorry' not in row['log']
            row['audit']=audit(p,names)
            if arm=='direct':assert row['audit']['types']==o['rows'][0]['audit']['types']
        o['rows'].append(row)
Path('examples.json').write_text(json.dumps(o,indent=2))
print('EXAMPLES PASSED')
