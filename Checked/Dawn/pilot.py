"""Short end-to-end validation before the full study. Output is separate."""
import sys,json
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from Dawn import study as m
from Dawn import profile
from statistics import median
target=Path(sys.argv[1])
profile.main(target)
data=json.loads(target.read_text())
b=m.b
root=m.rapid.old.install.configure()
data.update(pilot=[],controls={})
for i in range(6):
    for k in ['Override','GCD','Mersenne','Tree','Adder']:
        if i>=2 and k in ['Tree','Adder']:continue
        with b.stage(b.goal(k)) as (base,files):
            for arm in (['serialOptimized','optimized'] if i%2==0 else ['optimized','serialOptimized']):
                dest=base/arm
                dest.mkdir()
                r,code,setup=b.build(dest,m.command(arm,root,files),root)
                assert code==m.generate('optimized',b.goal(k))
                data['pilot'].append(dict(task=k,index=i,arm=arm,**r))
                if i==0:
                    a=b.audit(dest,b.names(k))
                    assert a['replay'].strip()=='replaying Proof'
                    if arm=='optimized':assert a==last
                    last=a
    print('Pipeline pilot',i+1,flush=True)
for k in ['Override','GCD','Mersenne','Tree','Adder']:
    print(k,[round(median(r['ns'] for r in data['pilot'] if r['task']==k and r['arm']==a)/1e6,2)
             for a in ('serialOptimized','optimized')],flush=True)
m.check(data,root)
target.write_text(json.dumps(data,indent=2)+'\n')
