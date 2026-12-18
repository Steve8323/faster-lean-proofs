"""Paired project builds and separate measurements of Lean startup, Linux 4.36.0."""
from pathlib import Path
import argparse, hashlib, json, os, platform, subprocess, sys, tempfile, time
from contextlib import contextmanager
here = Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'Focus'))
from run import check, all_tasks, tasks, query_for, transform, rename, audit, sources
from emit import emit as previous
from index import make

compiler = here / 'prepare.pl'
flags = ['-M4800','-j1','-DElab.async=false','-Dlinter.all=false','-o','Proof.olean','Proof.lean']
new = ['Slice.pl','prepare.pl','Format.txt','Translate.txt','Tuple.txt','Tree.txt',
       'modules.txt','index.py','benchmark.py']
inputs = [p.read_text() for p in check.inputs]
methods = ('direct','cold','previous')


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def hashes():
    return {str(p.relative_to(check.base.parent)):digest(p.read_text())
            for p in sources+[here/n for n in new]}


def goal(task):
    return check.goals.read_text() if task=='Combined' else query_for(tasks.index(task))


def names(task):
    ids=range(7) if task=='Combined' else [tasks.index(task)]
    return [f'Item{i}.measured' for i in ids]


@contextmanager
def stage(query, definitions=inputs):
    with tempfile.TemporaryDirectory() as temp:
        p=Path(temp)
        files=[p/'Goal.lean']+[p/f.name for f in check.inputs[:len(definitions)]]
        for f,text in zip(files,[query]+definitions,strict=True):
            f.write_text(text)
        yield p,files


def generate(arm, query, definitions=inputs):
    if arm=='previous':
        return previous(definitions,query,'cold')
    with stage(query,definitions) as (_,files):
        return subprocess.check_output(['perl',compiler,arm,'-',*files],text=True)


def plan(n):
    for batch in (tasks,['Combined']):
        for i in range(n):
            for j in range(len(batch)):
                ix=(j+i)%len(batch)
                order=['direct','cold'] if (i+ix)%2 else ['cold','direct']
                # Keep the two primary measurements adjacent. Counterbalance the
                # historical measurement before and after each pair.
                order.insert(0 if (i//2+ix+i)%2==0 else 2,'previous')
                yield i,batch[ix],order


def timed(cmd,d):
    env=dict(os.environ, LEAN_NUM_THREADS='1', LEAN_IMPORT_WORKERS='1', LEAN_PATH=str(d))
    t=time.perf_counter_ns()
    r=subprocess.run(cmd,cwd=d,env=env,capture_output=True,text=True,timeout=120)
    ns=time.perf_counter_ns()-t
    return r.returncode,ns,r.stdout+r.stderr


def command(root,files,arm):
    if arm=='previous':
        return [sys.executable,'-S','-B',compiler.parent.parent/'Focus/emit.py','cold',*files]
    return ['perl',compiler,arm,root,*files]


def load_map(d,root):
    f=d/'Proof.setup.json'
    if not f.exists():return None
    return json.loads(f.read_text().replace(str(root)+'/lib/lean/','LIB/'))


def build(d,cmd,root):
    assert not list(d.iterdir())
    rc,ns,log=timed(cmd,d)
    code=(d/'Proof.lean').read_text()
    products={p.name:p.stat().st_size for p in sorted(d.glob('Proof.*')) if p.suffix!='.json'}
    assert rc==0 and 'sorry' not in log and 'error:' not in log and products['Proof.olean']>0,log[:1300]
    return dict(ns=ns,rc=rc,log=log,code_hash=digest(code),products=products),code,load_map(d,root)


def record(out,data):
    tmp=out.with_suffix('.partial')
    tmp.write_text(json.dumps(data,indent=2)+'\n')
    tmp.replace(out)


def builds(root,data,out):
    for i,task,order in plan(data['n']):
        with stage(goal(task)) as (p,files):
            for arm in order:
                d=p/arm
                d.mkdir()
                cmd=command(root,files,arm)
                r,code,config=build(d,cmd,root)
                print(i+1,task,arm,round(r['ns']/1e6,3),flush=True)
                assert data['code'].setdefault(task,{}).setdefault(arm,code)==code
                assert data['config'].setdefault(task,{}).setdefault(arm,config)==config
                data['rows'].append(dict(r,index=i,task=task,arm=arm))
            if i==0:
                a={arm:audit(p/arm,names(task)) for arm in order}
                if not a['direct']==a['cold']==a['previous']:
                    print('Audit mismatch',task,json.dumps(a),flush=True)
                    raise AssertionError(task)
                data['audit'][task]=a
                print('Replayed',task,flush=True)
        record(out,data)


def probes(data,root):
    # Header-only builds separate Lean cost from generating the input and
    # from kernel reduction. The primary measurements include setup generation.
    for i in range(data['n']):
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp)
            (p/'Proof.lean').write_text('module\nprelude\n')
            rc,ns,log=timed(['lean',*flags],p)
            assert rc==0 and not log and (p/'Proof.olean').stat().st_size
            data['empty_ns'].append(ns)
        for j,k in enumerate(all_tasks):
            task=all_tasks[(i+j)%len(all_tasks)]
            trial=['previous','plain','mapped']
            if i%2:trial.reverse()
            pos=(i//2+j)%3
            for how in trial[pos:]+trial[:pos]:
                arm='previous' if how=='previous' else 'cold'
                text=data['code'][task][arm].split('public section')[0]
                with tempfile.TemporaryDirectory() as tmp:
                    p=Path(tmp)
                    (p/'Proof.lean').write_text(text)
                    cmd=['lean',*flags]
                    config=data['config'][task][arm]
                    if how=='mapped' and config is not None:
                        (p/'Proof.setup.json').write_text(json.dumps(config).replace('LIB/',str(root)+'/lib/lean/'))
                        cmd.insert(1,'--setup=Proof.setup.json')
                    r,ns,log=timed(cmd,p)
                    assert r==0 and 'error:' not in log and (p/'Proof.olean').stat().st_size,log
                    data['headers'].append(dict(index=i,task=task,method=how,code_hash=digest(text),ns=ns))
        print('Startup probes',i+1,flush=True)


def tests(data):
    full=data['code']['Combined']['cold']
    prefix=data['code']['Combined']['direct'].split('namespace Item0')[0]
    assert full.startswith(prefix)
    yield 'original','\n'.join(inputs)+'\n'+full[len(prefix):],names('Combined'),True
    ds,q=transform({p.name:p.read_text() for p in check.inputs+[check.goals]})
    for a in ['direct','cold']:
        yield 'changed-'+a,generate(a,q,ds),[rename(n) for n in names('Combined')],True
    # Independent input exercising ordinary comparison notation and a replacement.
    ds=['''namespace Sample
def runtime (_n : Nat) : Bool := true
@[implemented_by runtime]
def fixed (n : Nat) : Bool := (n * 3) == n
end Sample
''']
    for arg,truth in [(0,'true'),(19,'false')]:
        q=f'open Sample\ntheorem good : fixed {arg} = {truth} := by decide +kernel\n'
        for a in ['direct','cold']:
            yield f'new-{arg}-{a}',generate(a,q,ds),['good'],True
    for a in ['direct','cold']:
        bad=goal('Override').replace(' = false :=',' = true :=')
        yield 'reject-'+a,generate(a,bad),[],False


def controls(data):
    for name,code,goals,valid in tests(data):
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp)
            (p/'Proof.lean').write_text(code)
            r,_,log=timed(['lean',*flags],p)
            assert (r==0)==valid and 'sorry' not in log,(name,log[:700])
            if not valid:assert 'error:' in log and not (p/'Proof.olean').exists()
            data['controls'][name]=dict(code_hash=digest(code),rc=r,log=log,
                                         audit=audit(p,goals) if valid else None)
            print('Control',name,flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    parser.add_argument('--pairs',type=int,default=10)
    args=parser.parse_args()
    if not __debug__ or os.getenv('PYTHONOPTIMIZE'):raise RuntimeError('Enable assertions')
    assert sys.platform=='linux' and args.pairs>=2 and args.pairs%2==0
    out=args.output.resolve()
    assert not out.exists() and not out.with_suffix('.partial').exists()
    root=Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip()).resolve()
    os.environ['PATH']=str(root/'bin')+os.pathsep+os.environ['PATH']
    assert ''.join(make(root/'src/lean'))==(here/'modules.txt').read_text()
    data=dict(n=args.pairs,sources=hashes(),platform=platform.platform(),python=platform.python_version(),
              cpu=next(s for s in Path('/proc/cpuinfo').read_text().splitlines() if 'model name' in s),
              lean=subprocess.check_output(['lean','--version'],text=True),
              perl=subprocess.check_output(['perl','-e','print $^V'],text=True),
              code={},config={},audit={},rows=[],controls={},headers=[],empty_ns=[])
    assert 'version 4.36.0,' in data['lean']
    print(data['lean'],data['cpu'],data['perl'],flush=True)
    builds(root,data,out)
    probes(data,root)
    controls(data)
    record(out,data)
    print('Complete',flush=True)

if __name__=='__main__':main()
