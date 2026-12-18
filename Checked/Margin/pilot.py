import subprocess as sp,time,sys,os,json,tempfile,re,hashlib
from pathlib import Path
D=Path.cwd()
inputs=['Control','BroadAlgDefs','BenchDefs','SHA256']
def build(arm,v,path):
    assert not list(path.iterdir())
    env=dict(os.environ,LEAN_PATH=str(path),LEAN_NUM_THREADS='1',LEAN_IMPORT_WORKERS='1')
    cmd=[sys.executable,'-B',str(D/'bundle.py'),arm,v,str(D/'DirectSeven.lean')]+[str(D/(n+'.lean')) for n in inputs]
    t=time.perf_counter_ns()
    r=sp.run(cmd,cwd=path,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True,timeout=120)
    wall=(time.perf_counter_ns()-t)/1e6
    times=list(map(int,re.findall(r'time: (\d+)ms',r.stdout)))
    print(arm,v,round(wall),r.returncode,times,flush=True)
    if r.returncode:print(r.stdout[:1500],flush=True)
    return dict(arm=arm,variant=v,ms=wall,cmd=cmd,log=r.stdout,times=times,rc=r.returncode)
if __name__=='__main__':
    for spec in sys.argv[1:]:
        a,v=spec.split('-')
        d=Path(tempfile.mkdtemp(dir=D))
        print('directory',d)
        r=build(a,v,d)
        (d/'result.json').write_text(json.dumps(r))
