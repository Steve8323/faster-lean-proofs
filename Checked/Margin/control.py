from pilot import *
import itertools,statistics
from mini_audit import audit
here=D
arms=['cold','direct','same']
orders=list(itertools.permutations(arms))
control=(here/'Control.lean').read_text()
q=(here/'DirectSeven.lean').read_text()
q=q[q.index('namespace Item6'):]
result=Path('control.json')
assert __debug__ and not result.exists()
report=dict(code={},audit={},rows=[],query=q,control=control,src={n:(here/n).read_text() for n in ['mini.py','control.py','bundle.py','mini_audit.py']})
with tempfile.TemporaryDirectory(dir=here) as parent:
    f=Path(parent)/'Input.lean'
    f.write_text(q)
    def run(arm,i):
        with tempfile.TemporaryDirectory(dir=parent) as tmp:
            d=Path(tmp)
            assert not list(d.iterdir())
            cmd=[sys.executable,'-B',str(here/'mini.py'),arm,str(f),str(here/'Control.lean')]
            env=dict(os.environ,LEAN_PATH=tmp,LEAN_NUM_THREADS='1',LEAN_IMPORT_WORKERS='1')
            start=time.perf_counter_ns()
            r=sp.run(cmd,cwd=d,env=env,capture_output=True,text=True,timeout=30)
            ms=(time.perf_counter_ns()-start)/1e6
            code=(d/'Proof.lean').read_text()
            log=r.stdout+r.stderr
            if i<0:
                assert r.returncode!=0 and not (d/'Proof.olean').exists() and 'error:' in log,log[:400]
                report['negative']=dict(rc=r.returncode,code=code,log=log)
                return
            assert r.returncode==0 and 'sorry' not in log,log[:400]
            assert report['code'].setdefault(arm,code)==code
            report['rows'].append(dict(arm=arm,i=i,ms=ms,rc=r.returncode,log=log,size=(d/'Proof.olean').stat().st_size))
            if i==0:
                a=audit(d,['Item6.measured'])
                report['audit'][arm]=a
                assert a['types']==report['audit']['cold']['types']
    for i in range(36):
        for arm in orders[i%6]: run(arm,i)
        if i%6==5: print('TRIPLES',i+1,flush=True)
    f.write_text(q.replace(' = false :=',' = true :='))
    run('cold',-1)
for arm in arms:
    times=[r['ms'] for r in report['rows'] if r['arm']==arm]
    print(arm,statistics.median(times),statistics.mean(times))
result.write_text(json.dumps(report,indent=2))
print('CONTROLS PASSED')
