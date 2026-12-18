"""Matched first-use and repeated clean project builds on one Linux CPU."""
from pathlib import Path
import argparse, json, os, platform, subprocess, sys, tempfile
import bridges
install=bridges.old.install

here = Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'Start'))
import benchmark as b

arms = ('direct', 'optimized', 'stockDirect', 'stockOptimized')
tasks = b.all_tasks
frontend = here/'prepare.pl'


def hashes():
    src=['prepare.pl','Nat.pl','study.py','bridges.py']
    return {**bridges.old.hashes(), **{'Checked/Scalar/'+n:b.digest((here/n).read_text()) for n in src}}


def plan(n):
    # Adjacent within each launcher. Every launcher and method runs first
    # an equal number of times for each goal. Rotate the goals too.
    for i in range(n):
        for j in range(len(tasks)):
            ix=(i+j)%len(tasks)
            custom=list(arms[:2])
            stock=list(arms[2:])
            if (i+ix)%2==0:custom.reverse()
            else:stock.reverse()
            order=custom+stock if (ix+i//2+i)%2==0 else stock+custom
            yield i,tasks[ix],order


def arm_code(arm):
    return 'direct' if arm in ('direct','stockDirect') else 'cold'


def generate(mode,query,defs=b.inputs):
    with b.stage(query,defs) as (_,files):
        return subprocess.check_output(['perl',frontend,mode,'-',*files],text=True)


def control_inputs(data):
    # Transfer cases use fresh input text. Build the originals with the
    # distribution CLI so that the generator has no say in elaborating them.
    codes=data['code']['Combined']
    prefix=definitions(data,'Combined')
    assert codes['optimized'].startswith(prefix)
    yield 'original','\n'.join(b.inputs)+'\n'+codes['optimized'][len(prefix):],b.names('Combined'),True
    defs,q=b.transform({p.name:p.read_text() for p in b.check.inputs+[b.check.goals]})
    for mode in ('direct','cold'):
        yield 'changed-'+mode,generate(mode,q,defs),[b.rename(n) for n in b.names('Combined')],True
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
        bad=b.goal('Override').replace(' = false :=',' = true :=')
        yield 'reject-'+a,generate(a,bad),[],False
    # Both a recursive datatype and a structure with field sizes exercise
    # automatic SizeOf lemmas. Test an actual use of rwa and the incorrect claim.
    src="""module
prelude
public import Init.Data.List.Basic
public section
inductive Branch where
  | empty
  | pair (x : Nat) (l r : Branch)
structure Entry where
  depth : Nat
  node : Branch
theorem useRwa (a b : Nat) (h : a = b) (k : b = 0) : a = 0 := by rwa [h]
"""
    yield 'datatype',src,['useRwa'],True
    yield 'rejection',src+'theorem impossible : 41 = 42 := by decide +kernel\n',[],False


def controls(data,root,driver):
    for name,code,names,valid in control_inputs(data):
        for kind,dst in [('stock',root),('custom',driver)]:
            if name=='original' and kind=='custom':continue
            key=kind+'-'+name
            with tempfile.TemporaryDirectory() as tmp:
                d=Path(tmp)
                (d/'Proof.lean').write_text(code)
                rc,_,msg=b.timed([dst/'bin/lean',*b.flags],d)
                assert rc==(0 if valid else 1) and 'sorry' not in msg,(key,rc,msg[:500])
                if not valid:assert 'error:' in msg and not (d/'Proof.olean').exists()
                data['controls'][key]=dict(code_hash=b.digest(code),rc=rc,log=msg,
                                          audit=b.audit(d,names) if valid else None)
                print('Control',key,flush=True)
            if kind=='custom' and valid:
                assert data['controls'][key]['audit']==data['controls']['stock-'+name]['audit']


def definitions(data,task):
    # Drop the helper library and all measured theorems, retaining the numeric lowering.
    src=data['code'][task]['optimized']
    stop=src.index('namespace Item')
    if 'namespace Checked.' in src:stop=min(stop,src.index('namespace Checked.'))
    return src[:stop]

def check_functions(data,root):
    for label,code,names,ok in bridges.checks():
        with tempfile.TemporaryDirectory() as tmp:
            d=Path(tmp)
            (d/'Proof.lean').write_text(code)
            rc,_,msg=b.timed([root/'bin/lean',*b.flags],d)
            print('Open check',label,rc,msg[:300],flush=True)
            assert rc==(0 if ok else 1) and 'sorry' not in msg,(label,msg[:600])
            if not ok:assert 'error:' in msg and not (d/'Proof.olean').exists()
            data['equivalence'][label]=dict(hash=b.digest(code),rc=rc,log=msg,
                                            audit=b.audit(d,names) if ok else None)


def probe(data,driver,i):
    for j in range(len(tasks)):
        k=tasks[(i+j)%len(tasks)]
        src=definitions(data,k)
        with tempfile.TemporaryDirectory() as tmp:
            d=Path(tmp)
            (d/'Proof.lean').write_text(src)
            args=[]
            setup=data['config'][k]['optimized']
            if setup:
                (d/'Proof.setup.json').write_text(json.dumps(setup).replace('LIB/',str(driver)+'/lib/lean/'))
                args.append('--setup=Proof.setup.json')
            rc,ns,log=b.timed([driver/'bin/lean',*b.flags[:-3],*args,*b.flags[-3:]],d)
            assert rc==0 and 'error:' not in log and (d/'Proof.olean').stat().st_size, (k,log[:300])
            data['definitions'].append(dict(index=i,task=k,ns=ns,code_hash=b.digest(src)))
    print('Probes',i+1,flush=True)


def run(data,out,root,driver):
    for index,task,order in plan(data['n']):
        with b.stage(b.goal(task)) as (base,files):
            for arm in order:
                d=base/arm
                d.mkdir()
                dst=root if arm.startswith('stock') else driver
                cmd=['perl',frontend,arm_code(arm),dst,*files]
                row,src,config=b.build(d,cmd,dst)
                print(index+1,task,arm,round(row['ns']/1e6,3),flush=True)
                assert data['code'].setdefault(task,{}).setdefault(arm,src)==src
                assert data['config'].setdefault(task,{}).setdefault(arm,config)==config
                data['rows'].append(dict(row,index=index,task=task,arm=arm))
            if index==0:
                audits={arm:b.audit(base/arm,b.names(task)) for arm in order}
                assert all(a==audits['direct'] for a in audits.values()),(task,[a['log'] for a in audits.values()])
                data['audit'][task]=audits
                print('Replayed',task,flush=True)
        b.record(out,data)
    for i in range(data['n']):
        for label in (['stock','custom'] if i%2==0 else ['custom','stock']):
            with tempfile.TemporaryDirectory() as tmp:
                d=Path(tmp)
                (d/'Proof.lean').write_text('module\nprelude\n')
                exe=(root if label=='stock' else driver)/'bin/lean'
                rc,ns,log=b.timed([exe,*b.flags],d)
                assert not rc and not log and (d/'Proof.olean').stat().st_size
                data['empty'].append(dict(index=i,arm=label,ns=ns))
        probe(data,driver,i)
    b.record(out,data)
    controls(data,root,driver)
    b.record(out,data)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('output',type=Path)
    p.add_argument('--pairs',type=int,default=10)
    args=p.parse_args()
    if not __debug__ or os.getenv('PYTHONOPTIMIZE'):raise RuntimeError('Enable assertions')
    out=args.output.resolve()
    assert args.pairs>=2 and args.pairs%2==0 and not out.exists() and not out.with_suffix('.partial').exists()
    root=install.configure()
    assert ''.join(b.make(root/'src/lean'))==(b.here/'modules.txt').read_text()
    with tempfile.TemporaryDirectory() as tmp:
        driver=Path(tmp)/'tool'
        tool=install.install(root,driver)
        print('Launcher',tool,flush=True)
        data=dict(n=args.pairs,sources=hashes(),platform=platform.platform(),python=platform.python_version(),
                  cpu=next(s for s in Path('/proc/cpuinfo').read_text().splitlines() if 'model name' in s),
                  lean=subprocess.check_output(['lean','--version'],text=True),
                  perl=subprocess.check_output(['perl','-e','print $^V'],text=True),
                  launcher=tool,code={},config={},audit={},rows=[],controls={},equivalence={},empty=[],definitions=[])
        run(data,out,root,driver)
        check_functions(data,root)
        b.record(out,data)
        print('Complete',flush=True)


if __name__=='__main__':main()
