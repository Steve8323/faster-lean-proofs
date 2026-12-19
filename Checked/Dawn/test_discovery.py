"""Test toolchain lookup and error propagation. No Lean executable is needed.

A shell stub consumes the exact bytes sent by Perl and deliberately fails.
This is a routing test only. For real proof checks use study.py with stock Lean.
"""
import os
from pathlib import Path
import subprocess
import tempfile

here = Path(__file__).resolve().parent


def executable(file, code):
    file.parent.mkdir(parents=True, exist_ok=True)
    file.write_text('#!/bin/sh\nset -eu\n' + code + '\n')
    file.chmod(0o755)


def test(base):
    dist = base / 'test distribution'
    binary = dist / 'bin/lean'
    prelude = dist / 'lib/lean/Init/Prelude.olean'
    prelude.parent.mkdir(parents=True)
    prelude.touch()
    executable(binary, """
if [ "$1" = "--print-prefix" ]; then
  echo prefix >> "$TRACE"
  echo "$DIST"
  exit 0
fi
test "$LEAN_SYSROOT" = "$DIST"
test "$ELAN_TOOLCHAIN" = "$TOOLCHAIN"
test "$LEAN_NUM_THREADS" = 1 && test "$LEAN_IMPORT_WORKERS" = 1
echo launch >> "$TRACE"
cat > input
cmp input Proof.lean
test -s Proof.setup.json
exit 29
""")
    elan = base / 'test elan'
    executable(elan / 'bin/lean', 'exit 43')
    executable(elan / 'bin/elan', """
test "$1" = which && test "$2" = lean
test "$ELAN_TOOLCHAIN" = "$TOOLCHAIN"
echo elan >> "$TRACE"
echo "$DIST/bin/lean"
""")
    fallback = base / 'indirect/bin'
    fallback.mkdir(parents=True)
    (fallback / 'lean').symlink_to(binary)
    trace = base / 'trace'
    toolchain = (here.parent / 'lean-toolchain').read_text().strip()
    for j, (folder, calls) in enumerate([(binary.parent, []), (elan / 'bin', ['elan']),
                                         (fallback, ['prefix'])]):
        env = dict(os.environ, PATH=str(folder) + os.pathsep + os.environ['PATH'],
                   ELAN_HOME=str(elan), TRACE=str(trace), TOOLCHAIN=toolchain, DIST=str(dist))
        for arm in ('direct', 'optimized'):
            dest = base / f'fresh directory {j} {arm}'
            trace.write_text('')
            cmd = ['sh', here / 'build.sh', dest, arm]
            r = subprocess.run(cmd, env=env, text=True, capture_output=True, timeout=15)
            assert r.returncode == 29 and 'Lean exited 29' in r.stderr, r
            assert trace.read_text().splitlines() == calls + ['launch']
            assert (dest / 'input').read_bytes() == (dest / 'Proof.lean').read_bytes()
            assert not (dest / 'Proof.olean').exists()
            trace.write_text('')
            r = subprocess.run(cmd, env=env, text=True, capture_output=True, timeout=15)
            assert r.returncode != 0 and 'launch' not in trace.read_text()
    print('Checked distribution, elan and fallback lookup, stdin and failing exits for both proof methods.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    with tempfile.TemporaryDirectory() as folder:
        test(Path(folder).resolve())
