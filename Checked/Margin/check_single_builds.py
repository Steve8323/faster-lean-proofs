"""Check the saved one-theorem builds offline. This does not invoke Lean."""
import contextlib
import io
import json
import math
from pathlib import Path
import re
from statistics import median
import sys

import check
from bundle import generate


results = check.base / 'results' / 'margin'
arms = ('cold', 'direct')


def order(n):
    for i in range(n):
        for k in range(len(check.labels)):
            j = (k + i) % len(check.labels)
            for arm in (arms if (i + j) % 2 == 0 else arms[::-1]):
                yield i, check.labels[j], arm


def verify(data):
    if not __debug__:
        raise RuntimeError('Use Python with assertions enabled')
    reference = json.loads((results / 'installed' / 'suite.json').read_text())
    with contextlib.redirect_stdout(io.StringIO()):
        check.verify(reference)
    stock = reference['audit']['stock']
    n = data['n']
    assert n == 10 and data['variant'] == 'standard'
    assert data['lean'] == reference['lean']
    drivers = ['bundle.py', 'pilot.py', 'check.py', 'single_builds.py', 'mini_audit.py']
    files = check.inputs + [check.goals] + [check.here / f for f in check.rules + drivers]
    assert data['sources'] == {p.name: check.digest(p.read_text()) for p in files}
    rows = data['rows']
    assert [(r['index'], r['task'], r['arm']) for r in rows] == list(order(n))
    assert set(data['code']) == set(data['audit']) == set(check.labels)

    goals = check.goals.read_text()
    imports = goals.split('namespace Item0', 1)[0]
    defs = [p.read_text() for p in check.inputs]
    for j, label in enumerate(check.labels):
        name = f'Item{j}.measured'
        block = re.search(rf'(?ms)^namespace Item{j}\n.*?^end Item{j}\n', goals)
        assert block and block[0].count(':= by decide +kernel') == 1, label
        ax = [s for s in stock['log'].splitlines() if s.startswith(f"'{name}' ")]
        assert len(ax) == 1, name
        assert set(data['code'][label]) == set(data['audit'][label]) == set(arms)
        for arm in arms:
            code = data['code'][label][arm]
            assert code == generate(defs, imports + block[0], arm), (label, arm)
            audit = data['audit'][label][arm]
            assert audit['types'] == {name: stock['types'][name]}, (label, arm)
            assert audit['log'].strip().splitlines() == ax, (label, arm)
            assert audit['replay'].strip() == 'replaying Proof', (label, arm)

    for r in rows:
        arm, label = r['arm'], r['task']
        code = data['code'][label][arm]
        assert r['variant'] == 'standard' and r['rc'] == 0
        cmd = r['cmd']
        assert cmd[1] == '-B' and Path(cmd[2]).name == 'bundle.py'
        assert cmd[3:5] == [arm, 'standard']
        assert [Path(x).name for x in cmd[5:]] == [p.name for p in [check.goals] + check.inputs]
        assert r['hash'] == check.digest(code)
        files = r['artifacts']
        assert files['Proof.lean'] == len(code.encode()) and files['Proof.olean'] == r['bytes']
        for ext in ('olean', 'olean.server', 'olean.private', 'ir'):
            size = files['Proof.' + ext]
            assert type(size) is int and size > 0
        assert 'sorry' not in r['log'] and 'error:' not in r['log']
        times = [int(x) for x in re.findall(r'time: (\d+)ms', r['log'])]
        assert len(times) == 1 and times == r['times']
        ms = r['ms']
        assert type(ms) in (int, float) and math.isfinite(ms) and ms > 0 and times[0] <= ms + 1

    print(data['lean'].strip(), data['cpu'].strip(), data['platform'], sep='\n')
    print('Verified source, order, times and first-build type, axiom and replay records.')
    print('Wall medians in ms. Ratios divide direct by optimized. Wins count faster optimized builds.')
    print(f'{"Task":12} {"Direct":>10} {"Optimized":>10} {"Ratio":>9} {"Wins":>8}')
    direct = cold = wins = 0
    for label in check.labels:
        a, b = ([r['ms'] for r in rows if r['task'] == label and r['arm'] == arm]
                for arm in ('direct', 'cold'))
        x, y = median(a), median(b)
        w = sum(u > v for u, v in zip(a, b))
        print(f'{label:12} {x:10.2f} {y:10.2f} {x/y:8.4f}x {w:5}/{n}')
        direct += x
        cold += y
        wins += w
    print(f'{"Sum medians":12} {direct:10.2f} {cold:10.2f} {direct/cold:8.4f}x {wins:5}/{n*len(check.labels)}')


if __name__ == '__main__':
    verify(json.loads((Path(sys.argv[1]) if len(sys.argv) > 1 else results / 'standalone.json').read_text()))
