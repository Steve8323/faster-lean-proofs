"""Validate the saved stock Lean startup pilot and summarize it without running Lean."""
import argparse
import json
import re
from pathlib import Path
from statistics import median
import sys
import verify_study as verify

here = Path(__file__).resolve().parent
from Dawn import profile, study


def check_timing(r):
    assert r['rc'] == 0 and type(r['ns']) is int and r['ns'] > 0
    assert 'error:' not in r['log'] and 'sorry' not in r['log']
    assert all(x >= 0 for x in r['stats'].values())


def check(record):
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    ref = json.loads(verify.reference.read_text())
    code = ref['code']['Override']['optimized']
    assert record['lean'] == ref['lean'] and record['platform'].startswith('Linux-')
    assert record['inputs'] == dict(empty=study.blank, header=code.split('public section')[0], proof=code)
    assert record['modes'] == profile.modes
    assert 'lean' in record['artifacts']
    for artifact in record['artifacts'].values():
        assert re.fullmatch('[0-9a-f]{64}', artifact['sha256']) and artifact['size'] > 0
    assert set(record['profiles']) == set(record['inputs'])
    for r in record['profiles'].values():
        check_timing(r)
        assert 'initialization' in r['log'] and 'total startup time in dynamic loader' in r['log']
    for name, key, tasks, methods, n in (
        ('stages', 'step', [None], ['version', 'prefix', 'deps', 'empty', 'header', 'proof'], 10),
        ('configurations', 'mode', ['empty', 'proof'], list(profile.modes), 8),
        ('term_trial', 'mode', [None], ['standard', 'prelude'], 8),
    ):
        rows = record[name]
        assert len(rows) == n * len(tasks) * len(methods)
        for task in tasks:
            for method in methods:
                group = [r for r in rows if r[key] == method and r.get('task') == task]
                assert [r['index'] for r in group] == list(range(n))
                for r in group:
                    check_timing(r)
                print(name, task or '', method, f"{median(r['ns'] for r in group)/1e6:.3f} ms")
    assert len(record['pilot']) == 44
    for key in ('Override', 'GCD', 'Mersenne', 'Tree', 'Adder'):
        n = 2 if key in ('Tree', 'Adder') else 6
        for arm in ('serialOptimized', 'optimized'):
            group = [r for r in record['pilot'] if r['task'] == key and r['arm'] == arm]
            assert [r['index'] for r in group] == list(range(n))
            for r in group:
                assert type(r['ns']) is int and r['ns'] > 0 and r['rc'] == 0
                assert 'error:' not in r['log'] and 'sorry' not in r['log']
                assert r['code_hash'] == study.b.digest(ref['code'][key]['optimized'])
                assert all(r['products']['Proof.'+ext] > 0 for ext in
                           ('lean', 'olean', 'olean.server', 'olean.private', 'ir', 'ir.sig'))
            print('Pilot', key, arm, f"{median(r['ns'] for r in group)/1e6:.3f} ms")
    verify.check_controls(record, ref)
    print('Checked the separate startup pilot and controls.')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('record', type=Path)
    check(json.loads(p.parse_args().record.read_text()))
