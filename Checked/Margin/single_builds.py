"""Time one theorem per clean Lean build. Run from a checkout on Linux."""
import argparse
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from check import digest, goals, here, inputs, labels, rules
import pilot
from mini_audit import audit


def query_for(j):
    """Keep the project's inputs, imports and original theorem namespace."""
    src = goals.read_text()
    block = re.search(rf'(?ms)^namespace Item{j}\n.*?^end Item{j}\n', src)
    assert block and block[0].count('#time theorem') == 1
    return src.split('namespace Item0')[0] + block[0]


def measure(n, out, stage):
    drivers = ['bundle.py', 'pilot.py', 'check.py', 'mini_audit.py', 'single_builds.py']
    sources = inputs + [goals] + [here / f for f in rules + drivers]
    version = subprocess.check_output(['lean', '--version'], text=True)
    if 'version 4.36.0,' not in version:
        raise SystemExit('Expected Lean 4.36.0')
    result = dict(n=n, variant='standard', lean=version,
                  cpu=next(x for x in Path('/proc/cpuinfo').read_text().splitlines() if 'model name' in x),
                  platform=platform.platform(), python=platform.python_version(),
                  sources={p.name: digest(p.read_text()) for p in sources},
                  rows=[], code={k:{} for k in labels}, audit={k:{} for k in labels})
    for p in sources:
        shutil.copyfile(p, stage / p.name)
    # Only query selection is input preparation. Both methods pay for the
    # full source pass and all generated lemmas inside the original timer.
    pilot.D = stage
    print(version.strip(), result['cpu'], flush=True)
    for i in range(n):
        for k in range(len(labels)):
            j = (k + i) % len(labels)
            task = labels[j]
            (stage / goals.name).write_text(query_for(j))
            arms = ['cold', 'direct'] if (i+j) % 2 == 0 else ['direct', 'cold']
            print('Pair', i+1, task, flush=True)
            with tempfile.TemporaryDirectory(dir=stage) as pair:
                for arm in arms:
                    d = Path(pair) / arm
                    d.mkdir()
                    row = pilot.build(arm, 'standard', d)
                    assert row['rc'] == 0 and len(row['times']) == 1
                    assert 'sorry' not in row['log'] and 'error:' not in row['log']
                    code = (d / 'Proof.lean').read_text()
                    assert result['code'][task].setdefault(arm, code) == code
                    artifacts = {p.name:p.stat().st_size for p in sorted(d.glob('Proof.*'))}
                    assert artifacts['Proof.olean'] > 0
                    row.update(task=task, index=i, hash=digest(code), artifacts=artifacts,
                               bytes=artifacts['Proof.olean'])
                    result['rows'].append(row)
                # Audit only after both members of this pair have finished.
                if i == 0:
                    for arm in arms:
                        result['audit'][task][arm] = audit(Path(pair)/arm, [f'Item{j}.measured'])
                    a, b = (result['audit'][task][arm] for arm in arms)
                    assert a['types'] == b['types'] and a['log'] == b['log']
                    print('Audit passed', task, flush=True)
            tmp = out.with_suffix(out.suffix + '.partial')
            tmp.write_text(json.dumps(result, indent=2) + '\n')
    tmp.rename(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--pairs', type=int, default=10)
    args = parser.parse_args()
    dest = args.output.resolve()
    if dest.exists() or Path(str(dest)+'.partial').exists():
        parser.error('Use a fresh output filename')
    if not __debug__ or os.environ.get('PYTHONOPTIMIZE') or sys.platform != 'linux':
        parser.error('Use Linux with Python assertions enabled')
    if args.pairs < 2 or args.pairs % 2:
        parser.error('Choose a positive even number of pairs')
    with tempfile.TemporaryDirectory() as tmp:
        measure(args.pairs, dest, Path(tmp))


if __name__ == '__main__':
    main()
