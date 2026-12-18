"""Check backend equivalence on open inputs, including the recursive function."""
from loops import *
def exact(s):
    for k,t in choices(s):
        if k not in ('base','full','prims','decl'):continue
        v=t.replace('Nat.beq','BEq.beq')
        yield k,v
        if k=='full':
            p=v.replace('BEq.beq y 0','@Decidable.decide (Eq y 0) (Nat.decEq y 0)').replace('BEq.beq (Nat.mod y 2) 1','@Decidable.decide (Eq (Nat.mod y 2) 1) (Nat.decEq (Nat.mod y 2) 1)')
            yield 'dec',p
            yield 'raw',p.replace(' y 0',' y (nat_lit 0)').replace(' y 2',' y (nat_lit 2)').replace(') 1 then',') 1 then')
def main():
    m.install.configure()
    data={}
    for task in ('Mersenne','GCD'):
        s=m.generate('direct',b.goal(task))
        intro=s.split('namespace Item')[0]
        variants=list(exact(s)) if task=='Mersenne' else list(pilot.variants(task,m.generate('cold',b.goal(task))))
        variants.insert(0,('direct',s))
        out=data[task]={}
        for i in range(5):
            for k,t in (variants[i:]+variants[:i])[::(-1)**i]:
                e=out.setdefault(k,{'ns':[],'source':t})
                if 'error' in e:continue
                rc,ns,msg=test(t)
                if rc or 'sorry' in msg:
                    e['error']=msg or str(rc)
                    print(task,k,'error',msg[:370])
                    continue
                e['ns'].append(ns)
                if i==0 and k!='direct':
                    check=intro+t[t.index('namespace TinyVM.Bench'):t.index('namespace Item')].replace('TinyVM.Bench','Other')
                    funcs=['modPowAux','modPow','checkMersenne127'] if task=='Mersenne' else ['wfGcd']
                    for f in funcs:check+=f'theorem eq_{f} : TinyVM.Bench.{f} = Other.{f} := Eq.refl TinyVM.Bench.{f}\n'
                    rc,_,msg=test(check)
                    print(task,k,'defeq',rc,msg[:285])
                    e['defeq']=[rc,msg]
        for k,e in out.items():
            if e['ns']:print(task,k,[round(t/1e6,2) for t in e['ns']],round(statistics.median(e['ns'])/1e6,2))
    Path(sys.argv[1]).write_text(json.dumps(data))
if __name__=='__main__':main()
