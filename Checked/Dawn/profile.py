"""Separate startup diagnostics for the official Linux Lean 4.36.0 executable."""
import argparse, hashlib, json, os, platform, resource, statistics, subprocess, tempfile, time
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'Rapid'))
import bench as m
b=m.b
modes={
    'plain':{},
    'main':{'LEAN_MAIN_USE_THREAD':'0'},
    'allocator':{'MIMALLOC_EAGER_COMMIT':'1','MIMALLOC_ARENA_EAGER_COMMIT':'1','MIMALLOC_PURGE_DELAY':'-1'},
    'thp':{'MIMALLOC_ALLOW_THP':'1','MIMALLOC_ARENA_EAGER_COMMIT':'1','MIMALLOC_PURGE_DELAY':'-1','MIMALLOC_THP':'1'},
    'compact':{'MIMALLOC_ALLOW_THP':'0','MIMALLOC_ARENA_EAGER_COMMIT':'0','MIMALLOC_EAGER_COMMIT':'0','MIMALLOC_PURGE_DELAY':'-1'},
    'bind':{'LD_BIND_NOW':'1'},
    'tmpfs':{},
    'main-compact':{'LEAN_MAIN_USE_THREAD':'0','MIMALLOC_ALLOW_THP':'0','MIMALLOC_EAGER_COMMIT':'0','MIMALLOC_PURGE_DELAY':'-1'},
}

def trial(root,code,flags,env,base=None):
    with tempfile.TemporaryDirectory(dir=base) as tmp:
        cwd=Path(tmp)
        (cwd/'Proof.lean').write_text(code)
        cfg=dict(os.environ,LEAN_PATH=tmp)
        cfg.update(env)
        old=resource.getrusage(resource.RUSAGE_CHILDREN)
        t=time.perf_counter_ns()
        p=subprocess.run([root/'bin/lean',*flags],cwd=cwd,env=cfg,capture_output=True,text=True,timeout=20)
        t=time.perf_counter_ns()-t
        cur=resource.getrusage(resource.RUSAGE_CHILDREN)
        fields=['ru_utime','ru_stime','ru_minflt','ru_majflt','ru_nvcsw','ru_nivcsw']
        result=dict(ns=t,rc=p.returncode,log=p.stdout+p.stderr,
                    stats={k:getattr(cur,k)-getattr(old,k) for k in fields})
        if '-o' in flags and p.returncode==0:
            assert all((cwd/('Proof.'+ext)).stat().st_size for ext in ('olean','olean.private','olean.server','ir','ir.sig'))
        return result

def main(target):
    root=m.old.install.configure()
    empty='module\nprelude\n'
    override=m.generate('optimized',b.goal('Override'))
    header=override.split('public section')[0]
    flags=b.flags
    d=dict(lean=subprocess.check_output(['lean','--version'],text=True),
           platform=platform.platform(),cpu=next((l for l in Path('/proc/cpuinfo').read_text().splitlines() if 'model name' in l),'unknown'),
           affinity=len(os.sched_getaffinity(0)),modes=modes,
           inputs={'empty':empty,'header':header,'proof':override},
           artifacts={},stages=[],configurations=[],profiles={})
    for f in [root/'bin/lean',*sorted((root/'lib/lean').glob('libleanshared*.so')),root/'lib/lean/libInit_shared.so']:
        if not f.is_file():continue
        with f.open('rb') as fp:
            h=hashlib.sha256()
            for chunk in iter(lambda:fp.read(1048576),b''):h.update(chunk)
        d['artifacts'][f.name]=dict(size=f.stat().st_size,sha256=h.hexdigest())
    print(d['cpu'],d['affinity'],flush=True)
    for name,code in d['inputs'].items():
        r=trial(root,code,['--profile',*flags],{'LD_DEBUG':'statistics'})
        assert r['rc']==0,r['log'][:400]
        d['profiles'][name]=r
        print(name,r['log'][:800],flush=True)
    stages=[('version',empty,['--version']),('prefix',empty,['--print-prefix']),('deps',empty,['--deps','Proof.lean']),
            ('empty',empty,flags),('header',header,flags),('proof',override,flags)]
    for i in range(10):
        order=stages[i%len(stages):]+stages[:i%len(stages)]
        for name,code,opts in order[::1 if i%2==0 else -1]:
            row=trial(root,code,opts,{})
            assert row['rc']==0,row['log'][:180]
            d['stages'].append(dict(step=name,index=i,**row))
    def show(rows,key):
        for k in dict.fromkeys(r[key] for r in rows):
            group=[r for r in rows if r[key]==k]
            print(k,'wall ms',round(statistics.median(r['ns'] for r in group)/1e6,3),
                  'cpu ms',round(statistics.median(sum(r['stats'][t] for t in ('ru_utime','ru_stime')) for r in group)*1e3,3),
                  'minor',statistics.median(r['stats']['ru_minflt'] for r in group),flush=True)
    show(d['stages'],'step')
    for i in range(len(modes)):
        for label,code in [('empty',empty),('proof',override)][::1 if i%2==0 else -1]:
            order=list(modes)
            for mode in order[i:]+order[:i]:
                env=modes[mode]
                opts=flags
                row=trial(root,code,opts,env,base='/dev/shm' if mode=='tmpfs' else None)
                assert row['rc']==0 and 'sorry' not in row['log'],row['log'][:400]
                d['configurations'].append(dict(task=label,mode=mode,index=i,**row))
        print('Configuration round',i+1,flush=True)
    for label in ('empty','proof'):
        print(label,flush=True)
        show([r for r in d['configurations'] if r['task']==label],'mode')
    d['term_trial']=[]
    normal=m.generate('optimized',b.goal('Mersenne'))
    term=(here/'term.lean').read_text()
    for i in range(8):
        for label,src in [('standard',normal),('prelude',term)][::1 if i%2==0 else -1]:
            row=trial(root,src,flags,{})
            assert row['rc']==0 and 'sorry' not in row['log'],row['log'][:250]
            d['term_trial'].append(dict(mode=label,index=i,**row))
    show(d['term_trial'],'mode')
    target.write_text(json.dumps(d,indent=2)+'\n')

if __name__=='__main__':
    main(Path(sys.argv[1]))
