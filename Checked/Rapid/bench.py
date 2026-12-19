"""Fresh stock Lean builds of the same seven inputs. Python 3.10+, Perl, Lean 4.36.0."""
from pathlib import Path
import argparse, json, os, platform, subprocess, sys, tempfile
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent/'Scalar'))
import study as old
b = old.b
tasks = old.tasks
arms = ('direct','optimized','previous')


def hashes():
    return {**old.hashes(), **{'Checked/Rapid/'+p.name:b.digest(p.read_text())
        for p in [here/'bench.py',here/'open_checks.py',*sorted(here.glob('*.pl')),*sorted(here.glob('*.txt'))]}}


def plan(n):
    # First two methods stay adjacent and alternate order. Also alternate the
    # older compiler before/after them. Rotate task order to spread drift.
    for i in range(n):
        for j in range(len(tasks)):
            ix = (i+j) % len(tasks)
            pair = list(arms[:2])
            if (ix+i)%2==0:pair.reverse()
            pair.insert(0 if (ix//2+i)%2 else 2,'previous')
            yield i,tasks[ix],pair


def command(arm,root,files):
    assert arm in arms
    script = here/'prepare.pl' if arm=='optimized' else old.frontend
    return ['perl',script,'direct' if arm=='direct' else 'cold',root,*files]


def generate(arm,query,defs=b.inputs):
    with b.stage(query,defs) as (_,files):
        return subprocess.check_output(command(arm,'-',files),text=True)


def controls(d):
    # Rebuild controls from their own inputs. "original" inserts the new
    # proof text into the complete user definitions without any lowering.
    for label,code,names,valid in old.control_inputs(d):
        if label=='changed-cold':
            defs,q=b.transform({p.name:p.read_text() for p in b.check.inputs+[b.check.goals]})
            code=generate('optimized',q,defs)
        if label=='reject-cold':
            code=generate('optimized',b.goal('Override').replace(' = false :=',' = true :='))
        if label in ('new-0-cold','new-19-cold'):
            arg,truth=(0,'true') if label=='new-0-cold' else (19,'false')
            q=f'open Sample\ntheorem good : fixed {arg} = {truth} := by decide +kernel\n'
            defs=['''namespace Sample
def runtime (_n : Nat) : Bool := true
@[implemented_by runtime]
def fixed (n : Nat) : Bool := (n * 3) == n
end Sample
''']
            code=generate('optimized',q,defs)
        yield label,code,names,valid


def check(data,root,reference="direct"):
    for name,code,names,valid in controls(data):
        with tempfile.TemporaryDirectory() as tmp:
            d=Path(tmp)
            (d/'Proof.lean').write_text(code)
            rc,_,msg=b.timed([root/'bin/lean',*b.flags],d)
            assert rc==(0 if valid else 1) and 'sorry' not in msg,(name,rc,msg[:1400])
            if not valid:assert 'error:' in msg and not (d/'Proof.olean').exists()
            data['controls'][name]=dict(code_hash=b.digest(code),rc=rc,log=msg,
                                      audit=b.audit(d,names) if valid else None)
            print('Control',name,'OK',flush=True)
    assert data['controls']['original']['audit']==data['audit']['Combined'][reference]
    for tag in ('changed','new-0','new-19'):
        assert data['controls'][tag+'-cold']['audit']==data['controls'][tag+'-direct']['audit']
    from open_checks import cases
    data['fix']={}
    for name,code,valid in cases():
        with tempfile.TemporaryDirectory() as tmp:
            d=Path(tmp)
            (d/'Proof.lean').write_text(code)
            rc,_,msg=b.timed([root/'bin/lean',*b.flags],d)
            assert rc==(0 if valid else 1) and 'sorry' not in msg,(name,rc,msg[:500])
            if not valid:assert 'error:' in msg and not (d/'Proof.olean').exists()
            data['fix'][name]=dict(code_hash=b.digest(code),rc=rc,log=msg,
                                   audit=b.audit(d,['same']) if valid else None)
    old.check_functions(data,root)


def measure(data,out,root):
    for i,k,order in plan(data['n']):
        with b.stage(b.goal(k)) as (base,files):
            for arm in order:
                d=base/arm
                d.mkdir()
                row,src,config=b.build(d,command(arm,root,files),root)
                print(i+1,k,arm,round(row['ns']/1e6,3),flush=True)
                assert data['code'].setdefault(k,{}).setdefault(arm,src)==src
                assert data['config'].setdefault(k,{}).setdefault(arm,config)==config
                data['rows'].append(dict(row,index=i,task=k,arm=arm))
            if i==0:
                audits={arm:b.audit(base/arm,b.names(k)) for arm in order}
                assert all(a==audits['direct'] for a in audits.values()),(k,audits)
                data['audit'][k]=audits
                print('Replayed',k,flush=True)
        b.record(out,data)
    # Outside the main timing series, measure an empty module and the
    # optimized imports and definitions, leaving out all proof helpers.
    for i in range(data['n']):
        with tempfile.TemporaryDirectory() as tmp:
            d=Path(tmp)
            (d/'Proof.lean').write_text('module\nprelude\n')
            rc,ns,log=b.timed([root/'bin/lean',*b.flags],d)
            assert rc==0 and not log and (d/'Proof.olean').stat().st_size
            data['empty'].append(ns)
        old.probe(data,root,i)
    b.record(out,data)
    check(data,root)
    b.record(out,data)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('output',type=Path)
    p.add_argument('--pairs',type=int,default=10)
    args=p.parse_args()
    if not __debug__ or os.getenv('PYTHONOPTIMIZE'):raise RuntimeError('Enable assertions')
    out=args.output.resolve()
    assert args.pairs>=2 and args.pairs%2==0 and not out.exists() and not out.with_suffix('.partial').exists()
    root=old.install.configure()
    assert ''.join(b.make(root/'src/lean'))==(b.here/'modules.txt').read_text()
    data=dict(n=args.pairs,sources=hashes(),platform=platform.platform(),python=platform.python_version(),
              cpu=next((s for s in Path('/proc/cpuinfo').read_text().splitlines() if 'model name' in s),'unknown'),
              lean=subprocess.check_output(['lean','--version'],text=True),
              perl=subprocess.check_output(['perl','-e','print $^V'],text=True),
              code={},config={},audit={},rows=[],controls={},equivalence={},empty=[],definitions=[])
    measure(data,out,root)
    print('Complete',flush=True)
