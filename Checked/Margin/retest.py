"""Run a fresh matched trial or its controls on Linux using the pinned tools."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from check import drivers, goals, here, inputs, rules, verify
import check_extra
import check_override


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('receipt', type=Path, help='New JSON file for this experiment')
    parser.add_argument('--pairs', type=int, default=6)
    parser.add_argument('--comparison', action='store_true', help='Run the standalone override comparison')
    parser.add_argument('--extras', action='store_true',
                        help='Also replay the generated proof suffix on the original algorithms and run examples')
    args = parser.parse_args()
    if args.comparison and args.extras:
        parser.error('Use --extras with the suite.')
    if args.pairs < 2:
        parser.error('Use at least two pairs for counterbalancing, or seven.sh for one build.')
    dest = args.receipt.resolve()
    extra_files = [dest.with_name(dest.stem+'-'+k+'.json') for k in ['original','examples','transfer']]
    for output in [dest]+(extra_files if args.extras else []):
        if output.exists():
            raise FileExistsError(output)
    if not __debug__ or os.environ.get('PYTHONOPTIMIZE'):
        raise SystemExit('Assertions must be enabled')
    if sys.platform != 'linux':
        raise SystemExit('Use Linux with Lean 4.36.0 for the benchmark.')
    if 'version 4.36.0,' not in subprocess.check_output(['lean','--version'],text=True):
        raise SystemExit('Expected Lean 4.36.0')
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        for p in inputs+[goals]+[here/f for f in drivers+rules]:
            shutil.copyfile(p,d/p.name)

        def run(*cmd):
            subprocess.run([sys.executable,'-B',*cmd],cwd=d,check=True)

        if args.comparison:
            for n in ['control.py','mini.py','mini_audit.py']:
                shutil.copyfile(here/n,d/n)
            run('control.py')
            shutil.copyfile(d/'control.json',dest)
            check_override.verify(json.loads(dest.read_text()))
            return

        run('confirm.py',str(args.pairs),'standard',str(dest))
        suite = json.loads(dest.read_text())
        verify(suite)
        if args.extras:
            for n in ['original.py','examples.py','mini_audit.py','transfer.py']:
                shutil.copyfile(here/n,d/n)
            run('original.py',str(dest))
            run('examples.py')
            run('transfer.py',str(dest))
            for p,out in zip(['original.json','examples.json','transfer.json'],extra_files):
                shutil.copyfile(d/p,out)
            check_extra.check_all(suite,*(json.loads(out.read_text()) for out in extra_files))


if __name__=='__main__':
    main()
