"""Short source-level diagnostics, not the end-to-end trial."""
from pathlib import Path
import json,sys,tempfile,statistics,subprocess
base=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(base/'Launcher'))
import measure as m
b=m.b

def rec(s):
    lib="""private noncomputable def loop (n b e m a : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat)
    (fun _ _ x => x)
    (fun _ prev x y z =>
      if Nat.beq y 0 then z
      else prev (Nat.mod (Nat.mul x x) m) (Nat.div y 2)
        (if Nat.beq (Nat.mod y 2) 1 then Nat.mod (Nat.mul z x) m else z)) n b e a
private theorem same (n : Nat) (m : Nat) : ∀ b e a,
    modPowAux n b e m a = loop n b e m a :=
  Nat.rec (motive := fun f => ∀ b e a, modPowAux f b e m a = loop f b e m a)
    (fun _ _ _ => rfl)
    (fun _ ih b e a => congrArg (fun z => if e == 0 then a else z)
      (ih ((b * b) % m) (e / 2) (if e % 2 == 1 then (a * b) % m else a))) n
private theorem step (b e m : Nat) : (modPow b e m == 1) = (loop 512 (b % m) e m 1 == 1) :=
  congrArg (fun z => z == 1) (same 512 m (b % m) e 1)
private theorem both {a b c d : Bool} (l : a = b) (r : c = d) :
    (a && c) = (b && d) := congr (congrArg Bool.and l) r
"""
    return s.replace('theorem measured',lib+'theorem measured').replace(':= by decide +kernel',''':=
  let m := (2 ^ 127) - 1
  Eq.trans (both (both (step 3 (m-1) m) (step 5 (m-1) m)) (step 7 (m-1) m))
    (by decide +kernel)''')

def variants(k,s):
    yield 'base',s
    if k=='Mersenne':
        cheap=s.replace('noncomputable def modPowAux','set_option bootstrap.genMatcherCode false in\nnoncomputable def modPowAux')
        yield 'matcher',cheap
        yield 'cleanup',cheap.replace('public section','public section\nset_option cleanup.letToHave false')
        term=cheap.replace('exp == 0','Nat.beq exp 0').replace('exp % 2 == 1','Nat.beq (Nat.mod exp 2) 1').replace('(acc * base) % m','Nat.mod (Nat.mul acc base) m').replace('(base * base) % m','Nat.mod (Nat.mul base base) m').replace('exp / 2','Nat.div exp 2').replace('base % m','Nat.mod base m')
        yield 'prims',term
        yield 'rec',rec(cheap)
        yield 'structured',term.replace('  | fuel + 1,','  | Nat.succ fuel,').replace('  | 0,','  | Nat.zero,').replace('acc => acc','acc => acc')
        yield 'drop',term.replace('public import Init.Tactics','public import Init.Notation').replace(':= by decide +kernel',':= by decide +kernel')
    if k=='GCD':
        raw=s.replace('noncomputable def','set_option debug.rawDecreasingByGoal true in\nnoncomputable def')
        yield 'raw',raw
        yield 'wf',raw.replace('Init.WFTactics','Init.WF')
        yield 'explicit', raw.replace('Init.WFTactics','Init.WF').replace('a % b','Nat.mod a b')
    if k=='Override':
        yield 'tight',s.replace('BEq.beq (HAdd.hAdd n 1) n','Nat.beq (Nat.add n 1) n')
        yield 'plain',s.replace('set_option maxHeartbeats 4000000\nset_option linter.unusedSimpArgs false\n','')
        yield 'compact',s.replace('BEq.beq (HAdd.hAdd n 1) n','Nat.beq (Nat.add n 1) n').replace('set_option maxHeartbeats 4000000\nset_option linter.unusedSimpArgs false\n','')

def main(out):
    root=m.install.configure()
    data={}
    for k in ('Mersenne','GCD','Override'):
        opts=list(variants(k,m.generate('cold',b.goal(k))))
        d=data[k]={}
        for ix in range(5):
            for key,src in (opts[ix:]+opts[:ix])[::(-1)**ix]:
                record=d.setdefault(key,dict(ns=[],src=src))
                if 'error' in record: continue
                with tempfile.TemporaryDirectory() as folder:
                    p=Path(folder)
                    (p/'Proof.lean').write_text(src)
                    rc,t,msg=b.timed([root/'bin/lean',*b.flags],p)
                    if rc or 'sorry' in msg:
                        print(k,key,'error',msg[:510],flush=True)
                        record['error']=msg or str(rc)
                    else:
                        record['ns'].append(t)
                        if ix==0:record['audit']=b.audit(p,b.names(k))
        for key,r in d.items():
            if r['ns']: print(k,key,[round(v/1e6,1) for v in r['ns']],round(statistics.median(r['ns'])/1e6,2),d['base']['audit']==r['audit'],flush=True)
        out.write_text(json.dumps(data))
if __name__=='__main__':main(Path(sys.argv[1]))
