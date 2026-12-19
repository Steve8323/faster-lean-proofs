"""Match direct and rewritten proofs under serial and overlapped stock Lean startup."""
import argparse
import json
import os
from pathlib import Path
import platform
import resource
import subprocess
import sys
import tempfile
import time

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / 'Rapid'))
import bench as rapid
b = rapid.b
tasks = rapid.tasks
arms = ('direct', 'optimized', 'serialDirect', 'serialOptimized')
blank = 'module\nprelude\n'
blank_config = dict(name='Proof', isModule=True, importArts={}, plugins=[], dynlibs=[], options={})


def hashes():
    files = ('study.py', 'emit.pl', 'pipeline.pl', 'build.sh')
    return {**rapid.hashes(), **{'Checked/Dawn/' + f: b.digest((here/f).read_text()) for f in files}}


def plan(n):
    # Alternate order within each pair. Balance which launch strategy runs first.
    for i in range(n):
        for j in range(len(tasks)):
            t = (i + j) % len(tasks)
            piped, serial = list(arms[:2]), list(arms[2:])
            if (i + t) % 2:
                piped.reverse()
            else:
                serial.reverse()
            order = serial + piped if (i + t // 2) % 2 else piped + serial
            yield i, tasks[t], order


def command(arm, root, files):
    assert arm in arms
    if arm.startswith('serial'):
        return rapid.command('direct' if arm == 'serialDirect' else 'optimized', root, files)
    mode = 'direct' if arm == 'direct' else 'cold'
    return ['perl', here/'pipeline.pl', mode, root, *files]


def generate(arm, query, defs=b.inputs):
    with b.stage(query, defs) as (_, files):
        if arm.startswith('serial'):
            cmd = command(arm, '-', files)
        else:
            mode = 'direct' if arm == 'direct' else 'cold'
            cmd = ['perl', '-e', 'require shift; print prepare_module(@ARGV)', here/'emit.pl', mode, *files]
        return subprocess.check_output(cmd, text=True)


def control_files():
    defs, query = b.transform({p.name: p.read_text() for p in b.check.inputs+[b.check.goals]})
    names = [b.rename(n) for n in b.names('Combined')]
    for arm, method in zip(arms[:2], ['direct', 'cold']):
        yield 'changed-'+method, arm, defs, query, names, True
        bad = b.goal('Override').replace(' = false :=', ' = true :=')
        yield 'reject-'+method, arm, b.inputs, bad, [], False


def controls():
    for label, arm, defs, query, names, valid in control_files():
        yield label, generate(arm, query, defs), names, valid


def check(data, root):
    for label, arm, defs, query, names, valid in control_files():
        with b.stage(query, defs) as (base, files):
            dest = base / arm
            dest.mkdir()
            rc, _, msg = b.timed(command(arm, root, files), dest)
            assert rc == (0 if valid else 1) and 'sorry' not in msg, (label, msg[:500])
            assert (dest/'Proof.olean').exists() == valid
            code = (dest/'Proof.lean').read_text()
            assert code == generate(arm, query, defs)
            audit = b.audit(dest, names) if valid else None
            data['controls'][label] = dict(code_hash=b.digest(code), rc=rc, log=msg, audit=audit)
            print('Control', label, 'OK', flush=True)
    assert data['controls']['changed-direct']['audit'] == data['controls']['changed-cold']['audit']


def cpu_ns():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return round(1e9*(r.ru_utime+r.ru_stime))


def empty_module(root, method, i):
    # The input and minimal setup description are prewritten for this
    # diagnostic only. No source generator or saved project is involved.
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        (d/'Proof.lean').write_text(blank)
        opts, stdin = [], None
        if method == 'pipeline':
            (d/'Proof.setup.json').write_text(json.dumps(blank_config))
            opts = ['--stdin', '--setup=Proof.setup.json']
            stdin = blank
        env = dict(os.environ, LEAN_PATH=str(d))
        cmd = [root/'bin/lean', *b.flags[:-3], *opts, *b.flags[-3:]]
        cpu = cpu_ns()
        start = time.perf_counter_ns()
        r = subprocess.run(cmd, input=stdin, cwd=d, env=env, capture_output=True, text=True, timeout=25)
        ns = time.perf_counter_ns()-start
        used = cpu_ns()-cpu
        log = r.stdout+r.stderr
        assert r.returncode == 0 and not log and (d/'Proof.olean').stat().st_size
        return dict(index=i, method=method, ns=ns, cpu_ns=used, rc=r.returncode, log=log)


def project(arm, dest, files, root):
    # Match the documented shell commands. No precomputed toolchain root,
    # no directory, no source generation or setup data before this timer.
    env = dict(os.environ)
    for name in ('LEAN_PATH', 'LEAN_SYSROOT', 'ELAN_TOOLCHAIN', 'LEAN_NUM_THREADS', 'LEAN_IMPORT_WORKERS'):
        env.pop(name, None)
    cmd = ['sh', here/'build.sh', dest, arm, *files]
    assert not dest.exists()
    cpu = cpu_ns()
    start = time.perf_counter_ns()
    r = subprocess.run(cmd, cwd=dest.parent, env=env, capture_output=True, text=True, timeout=120)
    ns = time.perf_counter_ns()-start
    used = cpu_ns()-cpu
    log = r.stdout+r.stderr
    assert r.returncode == 0 and 'error:' not in log and 'sorry' not in log, (arm,log[:700])
    code = (dest/'Proof.lean').read_text()
    products = {p.name:p.stat().st_size for p in dest.glob('Proof.*') if p.suffix != '.json'}
    assert products['Proof.olean'] > 0
    row = dict(ns=ns, cpu_ns=used, rc=r.returncode, log=log, code_hash=b.digest(code), products=products)
    return row, code, b.load_map(dest,root)


def measure(data, out, root):
    for i, task, order in plan(data['n']):
        with b.stage(b.goal(task)) as (base, files):
            for arm in order:
                dest = base / arm
                row, code, setup = project(arm, dest, files, root)
                print(i+1, task, arm, round(row['ns']/1e6, 3), flush=True)
                assert data['code'].setdefault(task, {}).setdefault(arm, code) == code
                assert data['config'].setdefault(task, {}).setdefault(arm, setup) == setup
                data['rows'].append(dict(row, index=i, task=task, arm=arm))
            for left, right in zip(arms[:2], arms[2:]):
                assert data['code'][task][left] == data['code'][task][right]
                assert data['config'][task][left] == (data['config'][task][right] or blank_config)
            if i == 0:
                audits = {arm:b.audit(base/arm, b.names(task)) for arm in order}
                assert all(a == audits['direct'] for a in audits.values()), task
                data['audit'][task] = audits
                print('Replayed',task,flush=True)
        b.record(out, data)
    for i in range(data['n']):
        for method in ('serial','pipeline')[::1 if i % 2 == 0 else -1]:
            data['empty'].append(empty_module(root, method, i))
    b.record(out, data)
    check(data, root)
    b.record(out, data)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--pairs', type=int, default=10)
    args = parser.parse_args()
    if not __debug__ or os.getenv('PYTHONOPTIMIZE'):
        raise RuntimeError('Enable assertions')
    out = args.output.resolve()
    assert args.pairs >= 2 and args.pairs % 2 == 0
    assert not out.exists() and not out.with_suffix('.partial').exists()
    root = rapid.old.install.configure()
    assert ''.join(b.make(root/'src/lean')) == (b.here/'modules.txt').read_text()
    data = dict(n=args.pairs, sources=hashes(), platform=platform.platform(), python=platform.python_version(),
                cpu=next((l for l in Path('/proc/cpuinfo').read_text().splitlines() if 'model name' in l),'unknown'),
                affinity=len(os.sched_getaffinity(0)), lean=subprocess.check_output(['lean','--version'], text=True),
                perl=subprocess.check_output(['perl','-e','print $^V'], text=True),
                code={}, config={}, audit={}, rows=[], controls={}, empty=[])
    measure(data, out, root)
    print('Complete', flush=True)
