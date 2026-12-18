"""Independent short-build repeatability check with a second identical direct build."""
from itertools import permutations
import json, platform, resource, subprocess, sys, tempfile
from pathlib import Path
from statistics import median

import study as s

b = s.b
tasks = ('Mersenne', 'GCD', 'Override')
launchers = ('custom', 'stock')
methods = ('direct', 'optimized', 'repeat')
orders = list(permutations(methods))
cycles = 24


def plan():
    for i in range(cycles):
        for j in range(len(tasks)):
            k = (i + j) % len(tasks)
            for launcher in launchers[::(-1)**(i + k)]:
                for method in orders[(i + k + launchers.index(launcher)*3) % len(orders)]:
                    yield i, tasks[k], launcher, method


def usage():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return (round((r.ru_utime + r.ru_stime) * 1e6), r.ru_nvcsw, r.ru_nivcsw)


def measure():
    root = s.install.configure()
    with tempfile.TemporaryDirectory() as tmp:
        tool = Path(tmp) / 'installation'
        installed = s.install.install(root, tool)
        results = dict(lean=subprocess.check_output(['lean','--version'],text=True),
                       platform=platform.platform(), launcher=installed, sources=s.hashes(),
                       script=b.digest(Path(__file__).read_text()), rows=[])
        sources = {}
        for i, task, launcher, method in plan():
            mode = 'cold' if method == 'optimized' else 'direct'
            dst = tool if launcher == 'custom' else root
            with b.stage(b.goal(task)) as (base, files):
                d = base / 'out'
                d.mkdir()
                start = usage()
                row, code, _ = b.build(d, ['perl', s.frontend, mode, dst, *files], dst)
                cpu, vol, inv = (v-u for u,v in zip(start, usage(), strict=True))
                assert sources.setdefault((task,mode),code)==code
                results['rows'].append(dict(row,index=i,task=task,launcher=launcher,
                    method=method,cpu_us=cpu,voluntary=vol,involuntary=inv))
            if len(results['rows']) % 72 == 0:
                print('Repeatability builds',len(results['rows']),flush=True)
        return results


def verify(d, original):
    assert d['sources'] == original['sources'] == s.hashes()
    assert d['lean'] == original['lean']
    assert d['script'] == b.digest(Path(__file__).read_text())
    assert len(d['rows']) == cycles*3*2*3 and d['launcher']['ns']>0
    samples = {}
    for r, key in zip(d['rows'], plan(), strict=True):
        i,task,launcher,method = key
        assert key == tuple(r[k] for k in ('index','task','launcher','method'))
        ref = original['code'][task]['optimized' if method=='optimized' else 'direct']
        assert r['code_hash']==b.digest(ref) and r['products']['Proof.lean']==len(ref.encode())
        assert r['rc']==0 and r['log']=='' and r['products']['Proof.olean']>0
        for k in ('cpu_us','ns'):
            assert type(r[k]) is int and r[k]>0
        samples.setdefault((task,launcher,method),[]).append(r)
    print('Task / launcher   Wall median ratio   CPU median ratio   Wall wins   CPU wins   Same-source range')
    for task in tasks:
        for launcher in launchers:
            a,best,twin=[samples[(task,launcher,k)] for k in methods]
            def summarize(field):
                direct=[r[field] for r in a]
                opt=[r[field] for r in best]
                return median(direct)/median(opt),sum(x>y for x,y in zip(direct,opt,strict=True))
            wall,w=summarize('ns')
            cpu,c=summarize('cpu_us')
            null=[r['ns']/t['ns'] for r,t in zip(a,twin,strict=True)]
            print(f'{task:<10} {launcher:6} {wall:11.3f}x {cpu:17.3f}x {w:9}/{cycles} {c:8}/{cycles} {min(null):10.3f}x to {max(null):.3f}x')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    out=Path(sys.argv[1])
    if len(sys.argv)==2:
        if out.exists():
            raise FileExistsError(out)
        result=measure()
        out.write_text(json.dumps(result,indent=2)+'\n')
    else:
        verify(json.loads(out.read_text()),json.loads(Path(sys.argv[2]).read_text()))
