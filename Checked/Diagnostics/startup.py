"""Measure fresh Lean processes and three small controls with a common timer."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from statistics import median

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent/'Focus'))
import run

probes = {'Bare': 'module\nprelude\n', 'Prelude': 'module\nprelude\npublic import Init.Prelude\n'}
cases = [*probes, 'Override', 'Mersenne', 'GCD']


def schedule():
    for i in range(10):
        for j in range(len(cases)):
            yield i, cases[(i+j) % len(cases)]


def probe(d, source):
    (d/'Proof.lean').write_text(source)
    env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_IMPORT_WORKERS='1', LEAN_PATH=str(d))
    cmd = ['lean','-M4800','-j1','-DElab.async=false','-Dlinter.all=false','-o','Proof.olean','Proof.lean']
    start = time.perf_counter_ns()
    res = subprocess.run(cmd, cwd=d, env=env, capture_output=True, text=True, timeout=120)
    ns = time.perf_counter_ns() - start
    assert res.returncode == 0 and not res.stderr and not res.stdout
    assert (d/'Proof.olean').stat().st_size
    return ns, run.check.digest(source)


def measure(path):
    data = dict(lean=subprocess.check_output(['lean','--version'],text=True),
                sources=run.hashes(), python=sys.version.split()[0],
                script=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), rows=[])
    assert 'version 4.36.0,' in data['lean']
    for i, task in schedule():
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)/'build'
            d.mkdir()
            if task in probes:
                ns, digest = probe(d, probes[task])
            else:
                goal = Path(td)/'Goal.lean'
                goal.write_text(run.query_for(run.tasks.index(task)))
                record, _ = run.build(d, goal, 'direct')
                ns, digest = record['ns'], record['code_hash']
            data['rows'].append([i, task, ns, digest])
    path.write_text(json.dumps(data, indent=2)+'\n')
    return data


def verify(data, main):
    assert data['script'] == hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    assert data['lean'] == main['lean'] and data['sources'] == main['sources'] == run.hashes()
    assert [(i,k) for i,k,_,_ in data['rows']] == list(schedule())
    for i,k,ns,digest in data['rows']:
        source = probes[k] if k in probes else main['code'][k]['direct']
        assert digest == run.check.digest(source) and type(ns) is int and ns > 0
    report(data)


def report(data):
    for name in cases:
        ms = median(ns for _,k,ns,_ in data['rows'] if k==name)/1e6
        print(f'{name}: {ms:.3f} ms' + ('' if name in probes else f', 3x budget {ms/3:.3f} ms'))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    dest = Path(sys.argv[1])
    if len(sys.argv)==3:
        verify(json.loads(dest.read_text()), json.loads(Path(sys.argv[2]).read_text()))
    else:
        assert not dest.exists()
        report(measure(dest))
