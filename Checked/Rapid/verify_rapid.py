"""Regenerate Rapid sources and audit saved stock Lean measurements offline.

Python 3.10+ and Perl are required. This checks recorded audits and timings.
It does not invoke Lean or time a new build.
"""
import argparse
import csv
import json
from pathlib import Path
import re
from statistics import median
import sys

import bench as m

b = m.b
sys.path.insert(0, str(b.check.base))
from Scalar import audit_release as scalar


def csv_rows(d):
    yield ['measurement', 'task', 'pair', 'order', 'method', 'wall_ns']
    for i, r in enumerate(d['rows']):
        yield ['build', r['task'], str(r['index'] + 1), str(i % len(m.arms) + 1),
               r['arm'], str(r['ns'])]
    for i, ns in enumerate(d['empty']):
        yield ['empty', 'Empty module', str(i + 1), '1', 'stock', str(ns)]
    for r in d['definitions']:
        yield ['definitions', r['task'], str(r['index'] + 1), '1', 'stock', str(r['ns'])]


def check_programs(d, ref):
    previous = {'direct': 'stockDirect', 'previous': 'stockOptimized'}
    for field in ('code', 'config', 'audit'):
        assert set(d[field]) == set(m.tasks), field
        for k in m.tasks:
            assert set(d[field][k]) == set(m.arms), (field, k)

    for k in m.tasks:
        names = b.names(k)
        for arm in m.arms:
            code = d['code'][k][arm]
            assert code == m.generate(arm, b.goal(k)), (k, arm, 'source')
            assert not re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|skipKernelTC)\b|#time', code)
            assert code.count('theorem measured :') == len(names)
            setup = scalar.prior.expected_setup(code) if '\nimport all Init.' in code else None
            assert d['config'][k][arm] == setup, (k, arm, 'setup')
            if arm in previous:
                for field in ('code', 'config'):
                    assert d[field][k][arm] == ref[field][k][previous[arm]], (k, arm, field)
            audit = d['audit'][k][arm]
            scalar.prior.audit(audit, names)
            assert audit == ref['audit'][k]['stockDirect'], (k, arm, 'statement, axioms or replay')
        assert d['code'][k]['direct'].count(':= by decide +kernel') == len(names)
        # The probe must use this experiment's regenerated definitions.
        # The original control checks the proof against unmodified inputs.
        defs = m.old.definitions(d, k)
        assert defs and d['code'][k]['optimized'].startswith(defs)
        assert 'theorem measured :' not in defs and 'namespace Checked.' not in defs


def check_measurements(d):
    n = d['n']
    assert len(d['rows']) == n * len(m.tasks) * len(m.arms)
    plan = list(m.plan(n))
    for k in m.tasks:
        orders = [(i, order) for i, task, order in plan if task == k]
        assert [i for i, _ in orders] == list(range(n))
        assert all(sorted(order) == sorted(m.arms) for _, order in orders)
        assert all(order.index('previous') != 1 for _, order in orders)
        assert sum(order[0] == 'previous' for _, order in orders) == n // 2
        assert sum(order.index('direct') < order.index('optimized') for _, order in orders) == n // 2

    expected = ((i, k, arm) for i, k, order in plan for arm in order)
    for row, (i, k, arm) in zip(d['rows'], expected, strict=True):
        assert type(row['index']) is int and (row['index'], row['task'], row['arm']) == (i, k, arm)
        assert scalar.positive(row['ns']) and type(row['rc']) is int and row['rc'] == 0
        assert isinstance(row['log'], str) and 'error:' not in row['log'] and 'sorry' not in row['log']
        code = d['code'][k][arm]
        assert row['code_hash'] == b.digest(code), (k, arm, i)
        products = row['products']
        assert products['Proof.lean'] == len(code.encode())
        for ext in ('olean', 'olean.private', 'olean.server', 'ir', 'ir.sig'):
            assert scalar.positive(products['Proof.' + ext]), (k, arm, i, ext)

    assert len(d['empty']) == n and all(scalar.positive(ns) for ns in d['empty'])
    assert len(d['definitions']) == n * len(m.tasks)
    for pos, r in enumerate(d['definitions']):
        i, j = divmod(pos, len(m.tasks))
        k = m.tasks[(i + j) % len(m.tasks)]
        assert type(r['index']) is int and (r['index'], r['task']) == (i, k)
        assert scalar.positive(r['ns']) and r['code_hash'] == b.digest(m.old.definitions(d, k))


def check_controls(d, ref):
    records = d['controls']
    expected = set()
    for name, source, names, valid in m.controls(d):
        assert name not in expected
        expected.add(name)
        r = records[name]
        assert r['code_hash'] == b.digest(source), name
        assert type(r['rc']) is int and r['rc'] == (0 if valid else 1), name
        log = r['log']
        assert isinstance(log, str) and 'sorry' not in log
        if valid:
            assert 'error:' not in log
            audit = r['audit']
            if name == 'datatype':
                assert audit['replay'].strip() == 'replaying Proof' and set(audit['types']) == set(names)
                assert audit['types']['useRwa'].startswith('Lean.Expr.forallE')
            else:
                scalar.prior.audit(audit, names)
            # Existing controls should prove exactly the same statements with
            # exactly the same axiom dependencies, even if the proofs changed.
            assert audit == ref['controls']['stock-' + name]['audit'], name
        else:
            assert r['audit'] is None and log.count('error:') == 1
            if name == 'reject-cold':
                assert 'Type mismatch' in log and 'Eq (trojanFalse 42) true' in log
            else:
                assert name in ('reject-direct', 'rejection')
                assert 'is false' in log
                assert ('41 = 42' if name == 'rejection' else 'trojanFalse 42 = true') in log
    assert set(records) == expected == {k[6:] for k in ref['controls'] if k.startswith('stock-')}
    assert records['original']['audit'] == ref['audit']['Combined']['stockDirect']
    for tag in ('changed', 'new-0', 'new-19'):
        assert records[tag + '-cold']['audit'] == records[tag + '-direct']['audit']
    assert d['equivalence'] == ref['equivalence']
    scalar.check_functions(d)
    from open_checks import cases
    tests=list(cases())
    assert set(d['fix'])=={name for name,_,_ in tests}
    for name,source,ok in tests:
        test=d['fix'][name]
        assert test['code_hash']==b.digest(source) and 'sorry' not in test['log']
        assert test['rc']==(0 if ok else 1)
        if ok:
            assert not test['log'] and test['audit']['log'].strip()=="'same' does not depend on any axioms"
            scalar.prior.audit(test['audit'],['same'])
        else:
            assert test['audit'] is None and 'is not definitionally equal' in test['log']
    print('Both open recursion equalities and both intentionally incorrect states checked.')


def report(d):
    n = d['n']
    print(d['lean'].strip(), d['platform'])
    print('Stock Lean clean builds (ms). First and median ratios divide direct by optimized.')
    print('Task          Direct  Optimized    First   Median  Minimum     Wins   Over 3x')
    table = {}
    for k in m.tasks:
        direct, opt, prev = ([r['ns'] for r in d['rows'] if r['task'] == k and r['arm'] == arm]
                             for arm in ('direct', 'optimized', 'previous'))
        table[k] = direct, opt, prev
        pairs = list(zip(direct, opt, strict=True))
        wins = sum(x > y for x, y in pairs)
        above = sum(x > 3 * y for x, y in pairs)
        worst = min(x / y for x, y in pairs)
        print(f'{k:10} {direct[0]/1e6:9.3f} {opt[0]/1e6:10.3f} {direct[0]/opt[0]:7.3f}x '
              f'{median(direct)/median(opt):7.3f}x {worst:7.3f}x {wins:4}/{n} {above:5}/{n}')
    print('Previous rewrites / optimized, same worker. 3x budget = first direct time / 3.')
    print('Task          Previous ms   First   Median    Wins   Budget ms   Defs median ms')
    for k, (direct, opt, prev) in table.items():
        defs = median(r['ns'] for r in d['definitions'] if r['task'] == k)
        wins = sum(x > y for x, y in zip(prev, opt, strict=True))
        print(f'{k:10} {prev[0]/1e6:12.3f} {prev[0]/opt[0]:7.3f}x {median(prev)/median(opt):7.3f}x '
              f'{wins:3}/{n} {direct[0]/3e6:11.3f} {defs/1e6:16.3f}')
    print(f"Empty module median {median(d['empty']) / 1e6:.3f} ms. Diagnostics are separate from builds.")


def verify(d):
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    ref = json.loads((b.check.base / 'results/scalar/trial.json').read_text())
    assert d['lean'] == ref['lean'] and 'version 4.36.0,' in d['lean']
    assert d['platform'].startswith('Linux-') and 'x86_64' in d['platform']
    assert type(d['n']) is int and d['n'] >= 2 and d['n'] % 2 == 0
    assert d['sources'] == m.hashes() and ref['sources'] == m.old.hashes()
    check_programs(d, ref)
    check_measurements(d)
    check_controls(d, ref)
    print('Verified sources, setup, build order, products, controls and recorded stock Lean audits.')
    report(d)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('record', type=Path)
    parser.add_argument('csv', type=Path, nargs='?')
    args = parser.parse_args()
    data = json.loads(args.record.read_text())
    verify(data)
    if args.csv is not None:
        with args.csv.open(newline='') as f:
            assert list(csv.reader(f)) == list(csv_rows(data)), 'CSV differs from the measurements'
        print('CSV matches all measurements.')
