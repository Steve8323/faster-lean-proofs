from audit import audit
from pilot import *
import platform
n=int(sys.argv[1])
v=sys.argv[2]
dest=Path(sys.argv[3])
assert __debug__ and n>=2 and not dest.exists()
sources={p.name:p.read_text() for p in D.iterdir() if p.suffix=='.lean' or p.name in ['Law.txt','Member.txt','pilot.py','bundle.py','audit.py','confirm.py']}
o=dict(n=n,variant=v,lean=sp.check_output(['lean','--version'],text=True),cpu=next(l for l in Path('/proc/cpuinfo').read_text().splitlines() if 'model name' in l),platform=platform.platform(),sources=sources,rows=[],audit={},code={})
for i in range(n):
    order=['cold','direct'] if i%2==0 else ['direct','cold']
    if i==0: order.append('stock')
    if i==n-1: order.insert(0,'stock')
    for arm in order:
        with tempfile.TemporaryDirectory(dir=D) as tmp:
            d=Path(tmp)
            r=build(arm,v,d)
            assert r['rc']==0 and 'sorry' not in r['log'] and len(r['times'])==7
            code=(d/'Proof.lean').read_text()
            assert o['code'].setdefault(arm,code)==code
            r['index']=i
            r['hash']=hashlib.sha256(code.encode()).hexdigest()
            r['bytes']=(d/'Proof.olean').stat().st_size
            r['artifacts']={p.name:p.stat().st_size for p in sorted(d.glob('Proof.*'))}
            assert r['bytes']>0
            o['rows'].append(r)
            dest.write_text(json.dumps(o,indent=2))
            if i==0:
                o['audit'][arm]=a=audit(d)
                assert o['audit']['cold']['types']==a['types']
                assert o['audit']['cold']['log']==a['log'], 'different axiom list for '+arm
                print('AUDIT PASS',arm,flush=True)
                dest.write_text(json.dumps(o,indent=2))
    a,b=[r for r in o['rows'] if r['index']==i and r['arm']!='stock']
    if a['arm']=='cold': a,b=b,a
    print('PAIR',i,round(a['ms']/b['ms'],4),flush=True)
print('FINISHED')
