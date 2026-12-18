"""Explore direct course-of-values recursion. Reject merely matching final answers."""
from pilot import *
import pilot
def lower(v):
    s='''noncomputable def modPowAux (n base exp m acc : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat → Nat → Nat → Nat → Nat) n
    (fun i ih x y q z =>
      Nat.casesOn (motive := fun j => Nat.below (motive := fun _ => Nat → Nat → Nat → Nat → Nat) j → Nat) i
        (fun _ => z)
        (fun _ prev =>
          if Nat.beq y 0 then z
          else prev.1 (Nat.mod (Nat.mul x x) q) (Nat.div y 2) q
            (if Nat.beq (Nat.mod y 2) 1 then Nat.mod (Nat.mul z x) q else z))
        ih)
    base exp m acc
'''
    if v=='rec':
        return '''noncomputable def modPowAux (n base exp m acc : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat)
    (fun _ _ x => x)
    (fun _ prev x y z =>
      if Nat.beq y 0 then z
      else prev (Nat.mod (Nat.mul x x) m) (Nat.div y 2)
        (if Nat.beq (Nat.mod y 2) 1 then Nat.mod (Nat.mul z x) m else z)) n base exp acc
'''
    if v=='fixed':
        s=s.replace('Nat → Nat → Nat → Nat → Nat','Nat → Nat → Nat → Nat').replace('x y q z','x y z').replace(' q else',' m else').replace(' q)',' m)').replace(' 2) q',' 2)').replace('    base exp m acc','    base exp acc')
    return s

def choices(s):
    cheap=dict(pilot.variants('Mersenne',s))['prims']
    yield 'base',s
    yield 'prims',cheap
    for opt in ('full','fixed','rec'):
        yield opt,s[:s.index('noncomputable def')]+lower(opt)+cheap[cheap.index('noncomputable def modPow ('):]
    yield 'rec-proof',rec(cheap).replace('Eq.trans (both (both (step 3 (m-1) m) (step 5 (m-1) m)) (step 7 (m-1) m))\n    (by decide +kernel)','''let h := both (both (step 3 (m-1) m) (step 5 (m-1) m)) (step 7 (m-1) m)
  Eq.trans h (by decide +kernel)''')
    yield 'decl',cheap.replace(':= (2 ^ 127) - 1',':= Nat.sub (Nat.pow 2 127) 1').replace('m127 - 1','Nat.sub m127 1').replace('modPow 3','Nat.beq (modPow 3').replace('modPow 5','Nat.beq (modPow 5').replace('modPow 7','Nat.beq (modPow 7').replace('m127 == 1','m127) 1')

def test(src):
    with tempfile.TemporaryDirectory() as d:
        p=Path(d)
        (p/'Proof.lean').write_text(src)
        rc,t,msg=b.timed(['lean',*b.flags],p)
        return rc,t,msg
def run():
    m.install.configure()
    s=m.generate('cold',b.goal('Mersenne'))
    intro=s.split('namespace Item4')[0]
    r= test(intro+"""open TinyVM.Bench
set_option pp.all true
#print modPowAux
#print modPowAux._f
#print modPowAux.match_1
#print Nat.brecOn
""")
    print('diagnostic',r[2][:4200])
    opts=list(choices(s))
    data={'pp':r[2],'methods':{}}
    for i in range(6):
        for k,t in (opts[i:]+opts[:i])[::(-1)**i]:
            e=data['methods'].setdefault(k,{'ns':[],'source':t})
            if 'error' in e:continue
            rc,ns,msg=test(t)
            if rc or 'sorry' in msg:
                e['error']=msg or str(rc)
                print('Mersenne',k,'error',msg[:370])
                continue
            e['ns'].append(ns)
            if i==0 and k not in ('base','rec-proof'):
                check=intro+t[t.index('namespace TinyVM.Bench'):t.index('namespace Item4')].replace('TinyVM.Bench','Other')+'''
theorem same : TinyVM.Bench.modPowAux = Other.modPowAux := Eq.refl _
theorem top : TinyVM.Bench.modPow = Other.modPow := Eq.refl _
'''
                rc,ns,msg=test(check)
                print('Mersenne',k,'defeq',rc,msg[:255])
                e['defeq']=[rc,msg]
    for k,e in data['methods'].items():
        if e['ns']:print(k,[round(t/1e6,2) for t in e['ns']],round(statistics.median(e['ns'])/1e6,2))
    Path(sys.argv[1]).write_text(json.dumps(data))
if __name__=='__main__':run()
