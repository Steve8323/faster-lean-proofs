"""Link a standalone frontend against the installed Lean 4.36.0 distribution."""
import hashlib, os, platform, shutil, subprocess, sys, time
from pathlib import Path

here = Path(__file__).resolve().parent

def configure():
    if sys.platform != 'linux' or platform.machine() != 'x86_64':
        raise SystemExit('Use the Linux x86-64 Lean toolchain')
    root=Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip()).resolve()
    os.environ.update(LEAN_SYSROOT=str(root), LEAN_NUM_THREADS='1', LEAN_IMPORT_WORKERS='1',
                      PATH=str(root/'bin')+os.pathsep+os.environ['PATH'])
    if 'version 4.36.0,' not in subprocess.check_output(['lean','--version'],text=True):
        raise SystemExit('Lean 4.36.0 required')
    return root

def install(root, target, source=here/'Driver.lean'):
    t=time.perf_counter_ns()
    target.mkdir()
    (target/'bin').mkdir()
    (target/'lib').symlink_to(root/'lib',target_is_directory=True)
    shutil.copyfile(source,target/'Driver.lean')
    exe=target/'bin/lean'
    subprocess.run(['lean','-j1','-c','Driver.c','Driver.lean'],cwd=target,check=True)
    subprocess.run(['leanc','-O2','-o','bin/lean','Driver.c',
                    root/'lib/lean/libinitialize_minimal.a','-no-pie','-Wl,--gc-sections',
                    '-Wl,--export-dynamic'],cwd=target,check=True)
    ns=time.perf_counter_ns()-t
    h=hashlib.sha256()
    with exe.open('rb') as f:
        for part in iter(lambda:f.read(1024*1024),b''): h.update(part)
    return dict(ns=ns, bytes=exe.stat().st_size, sha256=h.hexdigest())

if __name__=='__main__':
    print(install(configure(),Path(sys.argv[1]).resolve()))
