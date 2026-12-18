"""Untimed transfer, source-identity and negative checks on the emitted proofs."""
from run import (check, tasks, query_for, transform, rename, Path, os, sp, tempfile, audit)
from emit import emit


def plans():
    originals=[p.read_text() for p in check.inputs]
    query=check.goals.read_text()
    names=[f'Item{i}.measured' for i in range(len(tasks))]
    # Recheck the proof suffix in the full unpruned, executable source.
    direct=emit(originals,query,'direct')
    fast=emit(originals,query,'cold')
    common=direct.split('namespace Item0')[0]
    assert fast.startswith(common)
    full='\n'.join(originals)+'\n'+fast[len(common):]
    yield 'original',full,names,True

    # Renamed definitions and changed inputs, including the messages and tree size.
    files={p.name:p.read_text() for p in check.inputs+[check.goals]}
    changed,q=transform(files)
    for arm in ['direct','cold']:
        yield 'changed-'+arm,emit(changed,q,arm),[rename(n) for n in names],True

    # A second arithmetic operation and different inputs for the tiny import rule.
    src=['''namespace Sample
def runtime (_n : Nat) : Bool := true
@[implemented_by runtime]
def fixed (n : Nat) : Bool := (n * 3) == n
end Sample
''']
    for arg,truth in [(0,'true'),(19,'false')]:
        q=f'''open Sample
theorem good : fixed {arg} = {truth} := by decide +kernel
'''
        for arm in ['direct','cold']:
            yield f'new-{arg}-{arm}',emit(src,q,arm),['good'],True
    for arm in ['direct','cold']:
        bad=query_for(6).replace(' = false :=',' = true :=')
        yield 'reject-'+arm,emit(originals,bad,arm),[],False


def controls():
    records={}
    for key,code,names,valid in plans():
        with tempfile.TemporaryDirectory() as temp:
            p=Path(temp)
            (p/'Proof.lean').write_text(code)
            env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_IMPORT_WORKERS='1',LEAN_PATH=temp)
            r=sp.run(['lean','-M4800','-j1','-DElab.async=false','-Dlinter.all=false','-o',
                      'Proof.olean','Proof.lean'],cwd=p,env=env,capture_output=True,text=True,timeout=120)
            log=r.stdout+r.stderr
            assert (r.returncode==0)==valid and 'sorry' not in log,(key,log[:700])
            if not valid:
                assert 'error' in log and not (p/'Proof.olean').exists()
            records[key]=dict(hash=check.digest(code),rc=r.returncode,log=log,
                              audit=audit(p,names) if valid else None)
            print('Verified',key,flush=True)
    return records
