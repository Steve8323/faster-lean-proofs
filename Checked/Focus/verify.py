"""Verify offline source, measurement and proof consistency for the focused compiler."""
import csv
import itertools
import sys
import json
import re
from pathlib import Path
from statistics import median
import run
from run import check, tasks, all_tasks, query_for
from emit import emit


def stats(rows, task, arm='cold'):
    direct, fast = ([r['ns']/1e6 for r in rows if r['arm']==x and r['task']==task] for x in ['direct',arm])
    return (median(direct),median(fast),median(direct)/median(fast),
            sum(x>y for x,y in zip(direct,fast,strict=True)), min(x/y for x,y in zip(direct,fast,strict=True)))


def controls_ok(d, stock):
    from controls import plans
    saved = d['controls']
    assert set(saved)=={k for k,*_ in plans()}
    for k,code,names,valid in plans():
        r=saved[k]
        assert r['hash']==check.digest(code) and (r['rc']==0)==valid
        if valid:
            a=r['audit']
            assert set(a['types'])==set(names) and a['replay'].strip()=='replaying Proof'
            assert 'sorry' not in r['log'] and 'error' not in r['log']
            assert len(a['log'].splitlines())==len(names)
        else:
            assert r['audit'] is None and 'sorry' not in r['log']
            assert r['log'].count('error:')==1
            if k=='reject-direct':
                assert 'trojanFalse 42 = true' in r['log'] and 'is false' in r['log']
            else:
                assert 'Type mismatch' in r['log'] and 'Eq (trojanFalse 42) true' in r['log']
    assert saved['original']['audit']==stock
    for k in ['changed','new-0','new-19']:
        a,b=(saved[k+'-'+arm]['audit'] for arm in ['direct','cold'])
        assert a==b
        if k=='changed':
            assert a['log']==stock['log'].replace('.measured', '.newGoal')
        else:
            assert a['log'].strip()=="'good' does not depend on any axioms"
    assert d['code']['Mersenne']['direct']==d['code']['Mersenne']['cold']
    for task in all_tasks:
        a,b=(d['code'][task][x] for x in ['direct','cold'])
        assert a.split('public section')[0]==b.split('public section')[0] or task=='Override'
        # Same definitions before any generated helper, including the override.
        prefix=a.split('public section')[1].split('namespace Item')[0].strip()
        assert b.split('public section')[1].strip().startswith(prefix)
    m=d['code']['Import control']
    assert m['matched']==m['cold'].replace('Init.Prelude','Init.Tactics')
    assert m['matched'].split('public section')[0]==m['direct'].split('public section')[0]
    assert '@[implemented_by' in m['cold']
    print('Verified original-source replay, renamed inputs, new scalar examples and rejection of both false goals.')


def csv_rows(d):
    yield ['task','pair','order','method','wall_ns']
    prev=None
    for r in d['rows']:
        pair=(r['task'],r['index'])
        position=1 if pair!=prev else position+1
        prev=pair
        yield [pair[0],str(pair[1]+1),str(position),{'direct':'direct','cold':'optimized','matched':'matched'}[r['arm']],str(r['ns'])]
    for i,ns in enumerate(d['empty_ns']):
        yield ['Empty module (polling timer)',str(i+1),'1','lean',str(ns)]


def verify(d):
    if not __debug__:
        raise RuntimeError('Use Python with assertions enabled')
    ref=json.loads((check.base/'results/margin/installed/suite.json').read_text())
    import contextlib, io
    with contextlib.redirect_stdout(io.StringIO()):
        check.verify(ref)
    assert d['lean']==ref['lean'] and d['sources']==run.hashes()
    n=d['n']
    assert type(n) is int and n>=2 and n%2==0
    goalsets=all_tasks+['Import control']
    rows=d['rows']
    seq=[(i,task,arm) for i,task,arms in run.order(n) for arm in arms]
    perms=list(itertools.permutations(['direct','cold','matched']))
    seq.extend((i,'Import control',arm) for i in range(6 if n<10 else 36) for arm in perms[i%6])
    assert [(r['index'],r['task'],r['arm']) for r in rows]==seq
    assert set(d['code'])==set(d['audit'])==set(goalsets)
    assert len(d['empty_ns'])==10 and all(type(x) is int and x>0 for x in d['empty_ns'])
    defs=[p.read_text() for p in check.inputs]
    stock=ref['audit']['stock']
    for task in goalsets:
        j=tasks.index(task) if task in tasks else 6
        query=check.goals.read_text() if task=='Combined' else query_for(j)
        names=[f'Item{i}.measured' for i in (range(7) if task=='Combined' else [j])]
        arms={'cold','direct'}|({'matched'} if task=='Import control' else set())
        assert set(d['code'][task])==set(d['audit'][task])==arms
        for arm in arms:
            code=d['code'][task][arm]
            assert code==emit(defs,query,arm) and '#time' not in code
            assert not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe|skipKernelTC)\b',code)
            assert code.count('theorem measured :')==len(names)
            if arm=='direct':assert code.count(':= by decide +kernel')==len(names)
            aud=d['audit'][task][arm]
            assert aud['types']=={name:stock['types'][name] for name in names}, (task,arm,'types')
            assert aud['log'].splitlines()==[l for l in stock['log'].splitlines() if l.split("'")[1] in names], (task,arm,'axioms')
            assert aud['replay'].strip()=='replaying Proof'
    for r in rows:
        code=d['code'][r['task']][r['arm']]
        assert r['cmd'][1:]==['-S','-B','emit.py',r['arm'],'Goal.lean',*[p.name for p in check.inputs]]
        assert r['rc']==0 and type(r['ns']) is int and r['ns']>0 and r['code_hash']==check.digest(code)
        assert 'sorry' not in r['log'] and 'error:' not in r['log']
        assert r['products']['Proof.lean']==len(code.encode())
        for ext in ['olean','olean.private','olean.server','ir']:
            assert r['products']['Proof.'+ext]>0
    controls_ok(d,stock)
    print(d['lean'].strip(),d['platform'])
    print('Verified order, timings, generated sources, compiled types, axiom dependencies and first-pair replay logs.')
    print('Clean builds. Median milliseconds, ratio of medians, wins, lowest paired ratio.')
    for t in goalsets+['Equal imports']:
        a,b,r,w,m=stats(rows,'Import control' if t=='Equal imports' else t,'matched' if t=='Equal imports' else 'cold')
        print(f'{t:16} {a:9.3f} {b:9.3f} {r:7.4f}x {w:3d} {m:7.4f}x')
    print('Original empty-module diagnostic (polling timer, excluded), median ms',median(d['empty_ns'])/1e6)


if __name__=='__main__':
    record=json.loads(Path(sys.argv[1]).read_text())
    verify(record)
    if len(sys.argv)>2:
        with Path(sys.argv[2]).open(newline='') as f:
            assert list(csv.reader(f))==list(csv_rows(record))
        print('CSV agrees with all recorded measurements.')
