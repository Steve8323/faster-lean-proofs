"""Matched Linux clean builds. No project file, import snapshot or helper proof survives a build."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import platform
import re
import subprocess as sp
import sys
import tempfile
import time

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / 'Margin'))
import check
from mini_audit import audit
from single_builds import query_for
from transfer import transform, rename

tasks = check.labels
all_tasks = tasks + ['Combined']
sources = check.inputs+[check.goals]+[check.here/n for n in check.rules+[
    'bundle.py','pilot.py','check.py','single_builds.py','mini_audit.py','transfer.py']]
sources += [p for p in sorted(here.glob('*')) if p.suffix in ['.py','.lean','.txt'] and p.name != 'verify.py']
def hashes():
    return {str(p.relative_to(check.base.parent)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}


def build(d, file, arm):
    cmd = [sys.executable, '-S', '-B', str(here/'emit.py'), arm, str(file), *map(str, check.inputs)]
    env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_IMPORT_WORKERS='1', LEAN_PATH=str(d))
    assert not list(d.iterdir())
    start = time.perf_counter_ns()
    res = sp.run(cmd, cwd=d, env=env, capture_output=True, text=True, timeout=120)
    ns = time.perf_counter_ns() - start
    log = res.stdout + res.stderr
    print(arm, round(ns/1e6, 2), res.returncode, flush=True)
    if res.returncode or 'sorry' in log or 'error:' in log:
        raise RuntimeError(log[:1800])
    code = (d/'Proof.lean').read_text()
    products = {p.name:p.stat().st_size for p in sorted(d.glob('Proof.*'))}
    assert products['Proof.olean'] > 0
    return dict(arm=arm, ns=ns, log=log, rc=res.returncode, products=products,
                code_hash=check.digest(code), cmd=[Path(s).name for s in cmd]),code


def order(n):
    for i in range(n):
        for k in range(7):
            j=(i+k)%7
            yield i, tasks[j], (['cold','direct'] if (i+j)%2==0 else ['direct','cold'])
    for i in range(n):
        yield i, 'Combined', (['cold','direct'] if i%2==0 else ['direct','cold'])


def measure(data, out, tags):
    for i,task,arms in tags:
        print('Pair',i+1,task,flush=True)
        item=tasks.index(task) if task in tasks else 6
        names = [f'Item{j}.measured' for j in (range(7) if task=='Combined' else [item])]
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp)
            file=p/'Goal.lean'
            file.write_text(check.goals.read_text() if task=='Combined' else query_for(item))
            for arm in arms:
                d=p/arm
                d.mkdir()
                r,code=build(d,file,arm)
                assert data['code'].setdefault(task,{}).setdefault(arm,code)==code
                data['rows'].append(dict(r,task=task,index=i))
            if i==0:
                aud=data['audit'][task]={a:audit(p/a,names) for a in arms}
                for a in aud.values():
                    assert a['log']==aud['direct']['log'] and a['types']==aud['direct']['types'], (task,a['log'])
                print('Audit passed',task,flush=True)
        out.write_text(json.dumps(data,indent=2)+'\n')


def empty():
    """Diagnostic only. Time bare Lean separately without the source pass or imports."""
    env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_IMPORT_WORKERS='1')
    rows=[]
    for _ in range(10):
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp)/'Proof.lean').write_text('module\nprelude\n')
            env['LEAN_PATH']=tmp
            cmd=['lean','-M4800','-j1','-DElab.async=false','-Dlinter.all=false','-o','Proof.olean','Proof.lean']
            t=time.perf_counter_ns()
            sp.run(cmd,env=env,cwd=tmp,check=True,timeout=30)
            rows.append(time.perf_counter_ns()-t)
            assert (Path(tmp)/'Proof.olean').stat().st_size>0
    return rows


def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('output',type=Path)
    a.add_argument('--pairs',type=int,default=10)
    args=a.parse_args()
    out=args.output.resolve()
    assert __debug__ and not os.getenv('PYTHONOPTIMIZE') and not out.exists()
    assert sys.platform=='linux' and args.pairs>=2 and args.pairs%2==0
    data=dict(n=args.pairs,lean=sp.check_output(['lean','--version'],text=True),python=platform.python_version(),
              platform=platform.platform(),sources=hashes(),rows=[],code={},audit={})
    print(data['lean'],flush=True)
    assert 'version 4.36.0,' in data['lean']
    measure(data,out,order(args.pairs))
    data['empty_ns']=empty()
    print('Empty module ns',data['empty_ns'],flush=True)
    import itertools
    rotations=list(itertools.permutations(['direct','cold','matched']))
    measure(data,out,((i,'Import control', rotations[i%6]) for i in range(6 if args.pairs<10 else 36)))
    from controls import controls
    data['controls']=controls()
    out.write_text(json.dumps(data,indent=2)+'\n')
    print('COMPLETE',flush=True)


if __name__=='__main__':
    main()
