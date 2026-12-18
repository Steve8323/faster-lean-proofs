"""Offline audit of saved builds. Python 3.10+ and Perl. Launches no Lean processes."""
import csv
import json
import re
import sys
import contextlib
import io
from pathlib import Path
from statistics import median
import benchmark as b
from benchmark import check, all_tasks, methods, digest

labels={'cold':'optimized','previous':'v0.3 optimized','direct':'direct'}


def csv_rows(d):
    yield ['measurement','task','pair','order','method','wall_ns']
    for measurement,entries,field in [('build',d['rows'],'arm'),('header',d['headers'],'method')]:
        for i,r in enumerate(entries):
            method=r[field]
            if field=='arm':method=labels[method]
            yield [measurement,r['task'],str(r['index']+1),str(1+i%3),method,str(r['ns'])]
    for i,ns in enumerate(d['empty_ns']):
        yield ['empty','Empty module',str(i+1),'1','lean',str(ns)]


def times(d,k,a,header=False):
    key,field=('headers','method') if header else ('rows','arm')
    return [r['ns']/1e6 for r in d[key] if r['task']==k and r[field]==a]


def stats(d,k):
    x,y,z=[times(d,k,a) for a in methods]
    a,c,p=map(median,(x,y,z))
    return a,c,p,a/c,p/c,sum(u>v for u,v in zip(x,y,strict=True)),min(u/v for u,v in zip(x,y,strict=True))


def expected_setup(code):
    if not re.search(r'^public import Init\.',code,re.M):
        return None
    deps={}
    for line in (b.here/'modules.txt').read_text().splitlines():
        name,*imports=line.split()
        deps[name]=imports
    todo=re.findall(r'^public import (Init\.[\w.]+)$',code,re.M)
    banned=set(re.findall(r'^import all (Init\.[\w.]+)$',code,re.M))
    arts={}
    while todo:
        name=todo.pop()
        if name in arts or name in banned or name not in deps:continue
        base='LIB/'+name.replace('.','/')
        arts[name]=[[base+'.olean'],[base+'.ir.sig',base+'.ir']]
        todo.extend(deps[name])
    return dict(name='Proof',isModule=True,importArts=arts,plugins=[],dynlibs=[],options={})


def audit(a,names):
    assert set(a['types'])==set(names) and a['replay'].strip()=='replaying Proof'
    assert len(a['log'].splitlines())==len(names)
    assert all(a['types'][k].startswith('Lean.Expr.app') for k in names)


def controls(d,stock):
    c=d['controls']
    assert set(c)=={key for key,*_ in b.tests(d)}
    for key,code,names,valid in b.tests(d):
        r=c[key]
        assert digest(code)==r['code_hash'] and (r['rc']==0)==valid and 'sorry' not in r['log']
        if valid:
            assert 'error:' not in r['log']
            audit(r['audit'],names)
        else:
            assert r['audit'] is None and r['log'].count('error:')==1
            if key=='reject-direct':
                assert 'trojanFalse 42 = true' in r['log'] and 'is false' in r['log']
            else:
                assert 'Type mismatch' in r['log'] and 'Eq (trojanFalse 42) true' in r['log']
    assert c['original']['audit']==stock
    for key in ('changed','new-0','new-19'):
        aa,bb=[c[key+'-'+arm]['audit'] for arm in ('direct','cold')]
        assert aa==bb
        if key=='changed':assert aa['log']==stock['log'].replace('.measured','.newGoal')
        else:assert aa['log'].strip()=="'good' does not depend on any axioms"


def verify(d):
    if not __debug__:raise RuntimeError('Enable Python assertions')
    ref=json.loads((check.base/'results/margin/installed/suite.json').read_text())
    with contextlib.redirect_stdout(io.StringIO()):check.verify(ref)
    stock=ref['audit']['stock']
    assert d['sources']==b.hashes() and d['lean']==ref['lean']
    n=d['n']
    assert type(n) is int and n>=2 and n%2==0 and d['platform'].startswith('Linux-')
    assert set(d['config'])==set(d['audit'])==set(d['code'])==set(all_tasks)
    rows=d['rows']
    assert [(r['index'],r['task'],r['arm']) for r in rows]==[
        (i,k,a) for i,k,order in b.plan(n) for a in order]
    for k in all_tasks:
        assert set(d['code'][k])==set(d['config'][k])==set(d['audit'][k])==set(methods)
        names=b.names(k)
        assert sum(order.index('cold')<order.index('direct') for i,task,order in b.plan(n) if task==k)==n//2
        for a in methods:
            src=d['code'][k][a]
            assert src==b.generate(a,b.goal(k)) and '#time' not in src,(k,a)
            assert not re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|skipKernelTC)\b',src)
            assert src.count('theorem measured :')==len(names)
            if a=='direct':assert src.count(':= by decide +kernel')==len(names)
            config=d['config'][k][a]
            assert config==(None if a=='previous' else expected_setup(src)),(k,a)
            result=d['audit'][k][a]
            audit(result,names)
            assert result['types']=={name:stock['types'][name] for name in names},(k,a)
            assert result['log'].splitlines()==[l for l in stock['log'].splitlines() if l.split("'")[1] in names]
        direct,fast,old=[d['code'][k][a] for a in methods]
        assert (direct.split('public section')[0]==fast.split('public section')[0])==(k!='Override')
        prefix=direct.split('public section')[1].split('namespace Item')[0].strip()
        for text in (fast,old):
            assert text.split('public section')[1].strip().startswith(prefix),(k,'definitions')
        if k=='Override':assert '@[implemented_by' in fast and 'Init.Prelude' in fast
        if k=='Mersenne':assert direct==fast==old
    for r in rows:
        code=d['code'][r['task']][r['arm']]
        assert r['rc']==0 and r['code_hash']==digest(code) and type(r['ns']) is int and r['ns']>0
        assert 'error:' not in r['log'] and 'sorry' not in r['log']
        assert r['products']['Proof.lean']==len(code.encode())
        for ext in ['olean','olean.private','olean.server','ir','ir.sig']:
            assert r['products']['Proof.'+ext]>0
    assert len(d['empty_ns'])==n and all(type(x) is int and x>0 for x in d['empty_ns'])
    assert len(d['headers'])==len(all_tasks)*n*3
    for ix in range(0,len(d['headers']),3):
        i,j=divmod(ix//3,len(all_tasks))
        k=all_tasks[(i+j)%len(all_tasks)]
        trial=['previous','plain','mapped'][::(-1 if i%2 else 1)]
        pos=(i//2+j)%3
        for r,m in zip(d['headers'][ix:ix+3],trial[pos:]+trial[:pos],strict=True):
            assert (r['index'],r['task'],r['method'])==(i,k,m)
            src=d['code'][k]['previous' if m=='previous' else 'cold'].split('public section')[0]
            assert r['code_hash']==digest(src) and type(r['ns']) is int and r['ns']>0
    controls(d,stock)
    print('Verified source generation, module paths, all measurements, recorded statement types, axioms and replays.')
    print('Original definitions, changed inputs, new arithmetic and negative controls passed.')
    print(d['lean'].strip(),d['cpu'])
    print('End-to-end medians (ms), ratio of medians, wins and minimum paired ratio')
    print('Task               Direct   Optimized    Prior    Direct/new  Prior/new  Wins   Minimum')
    for k in all_tasks:
        a,c,p,r,t,w,m=stats(d,k)
        print(f'{k:14}  {a:10.3f} {c:10.3f} {p:9.3f}  {r:9.4f}x {t:9.4f}x {w:3d}   {m:7.4f}x')
    print('Lean startup with just the import header (ms), previous / new plain / new mapped')
    for k in all_tasks:
        print(f'{k:14}',*(f'{median(times(d,k,a,True)):9.3f}' for a in ('previous','plain','mapped')))
    print('Empty module (ms)',median(d['empty_ns'])/1e6)


if __name__=='__main__':
    record=json.loads(Path(sys.argv[1]).read_text())
    verify(record)
    if len(sys.argv)>2:
        with Path(sys.argv[2]).open(newline='') as f:
            assert list(csv.reader(f))==list(csv_rows(record))
        print('CSV matches all measurements.')
