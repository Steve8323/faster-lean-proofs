"""Verify the released records, regenerate every proof and recompute all reported ratios."""
from pathlib import Path
import contextlib, csv, io, json, re, sys
from statistics import median
import study as m
sys.path.insert(0, str(m.b.here))
import verify as prior

b=m.b


def times(d,k,arm):
    return [r['ns']/1e6 for r in d['rows'] if (r['task'],r['arm'])==(k,arm)]


def stats(d,k):
    direct,opt,stock,stock_opt=[times(d,k,arm) for arm in m.arms]
    definitions=[r['ns']/1e6 for r in d['definitions'] if r['task']==k]
    tool=d['launcher']['ns']/1e6
    return dict(direct=direct,optimized=opt,stockDirect=stock,stockOptimized=stock_opt,
                first=direct[0]/opt[0],central=median(direct)/median(opt),
                with_tool=stock[0]/(tool+opt[0]),stock=stock[0]/stock_opt[0],
                definitions=median(definitions),stock_vs_tool=median(stock_opt)/median(opt),
                wins=sum(x>y for x,y in zip(direct,opt,strict=True)),
                above=sum(x>3*y for x,y in zip(direct,opt,strict=True)))


def csv_rows(d):
    yield ['measurement','task','pair','order','method','wall_ns']
    yield ['installation','Launcher','1','1','compile and link',str(d['launcher']['ns'])]
    for i,r in enumerate(d['rows']):
        yield ['build',r['task'],str(r['index']+1),str(i%4+1),r['arm'],str(r['ns'])]
    for i,r in enumerate(d['empty']):
        yield ['empty','Empty module',str(r['index']+1),str(i%2+1),r['arm'],str(r['ns'])]
    for r in d['definitions']:
        yield ['definitions',r['task'],str(r['index']+1),'1','custom',str(r['ns'])]


def check_controls(d,ref):
    expected=set()
    records=d['controls']
    for label,code,names,valid in m.control_inputs(d):
        for arm in ('stock','custom'):
            if arm=='custom' and label=='original':continue
            k=arm+'-'+label
            expected.add(k)
            r=records[k]
            assert r['code_hash']==b.digest(code) and 'sorry' not in r['log']
            if valid:
                assert r['rc']==0 and 'error:' not in r['log']
                if label=='datatype':
                    a=r['audit']
                    assert a['replay'].strip()=='replaying Proof' and set(a['types'])==set(names)
                    assert a['types']['useRwa'].startswith('Lean.Expr.forallE')
                else:prior.audit(r['audit'],names)
                assert r['audit']==records['stock-'+label]['audit']
            else:
                assert r['rc']==1 and r['audit'] is None and r['log'].count('error:')==1
                if label=='reject-cold':
                    assert 'Type mismatch' in r['log'] and 'Eq (trojanFalse 42) true' in r['log']
                else:
                    assert 'is false' in r['log']
                    assert ('41 = 42' if label=='rejection' else 'trojanFalse 42 = true') in r['log']
    assert set(records)==expected and records['stock-original']['audit']==ref
    for tag in ('changed','new-0','new-19'):
        left,right=[records['custom-'+tag+'-'+a]['audit'] for a in ('direct','cold')]
        assert left==right
        if tag=='changed':
            assert left['log']==ref['log'].replace('.measured','.newGoal')
        else:assert left['log'].strip()=="'good' does not depend on any axioms"
    assert records['custom-datatype']['audit']['log'].strip()=="'useRwa' does not depend on any axioms"


def check_functions(d):
    records=d['equivalence']
    expected=set()
    for name,src,names,ok in m.bridges.checks():
        r=records[name]
        expected.add(name)
        assert r['hash']==b.digest(src) and 'sorry' not in r['log']
        assert r['rc']==(0 if ok else 1)
        if ok:
            a=r['audit']
            assert r['log']=='' and a['replay'].strip()=='replaying Proof'
            assert set(a['types'])==set(names)
            for n in names:
                tag='forallE' if n in ('eq_modPow','eq_checkMersenne127') else 'app'
                assert a['types'][n].startswith('Lean.Expr.'+tag+'\n')
            assert a['log'].splitlines()==[f"'{n}' does not depend on any axioms" for n in names]
        else:
            assert r['audit'] is None and r['log'].count('error:')==1
            if name=='wrong-operation':
                assert 'is not definitionally equal' in r['log'] and 'modPowAux' in r['log']
            else:assert 'valid 10 = false' in r['log'] and 'is false' in r['log']
    assert set(records)==expected
    assert records['sum-direct']['audit']==records['sum-cold']['audit']
    assert records['fold-fast']['audit']==records['fold-baseline']['audit']
    assert records['GCD-fast']['audit']==records['GCD-baseline']['audit']
    assert records['Mersenne-fast']['audit']['types']['eq_modPowAux']==records['Mersenne-baseline']['audit']['types']['eq_modPowAux']
    # Compare to the preceding functional run where available. In particular
    # recompilation of the quantified wrapper statements must agree.
    pilot=b.check.base/'results/scalar/check.json'
    if pilot.exists():assert records==json.loads(pilot.read_text())['equivalence']
    print('Open recursion checks, independent sum, changed arithmetic and false answers verified.')


def positive(n):
    return type(n) is int and n>0


def verify(d):
    if not __debug__:raise RuntimeError('Enable Python assertions')
    ref=json.loads((b.check.base/'results/margin/installed/suite.json').read_text())
    with contextlib.redirect_stdout(io.StringIO()):
        b.check.verify(ref)
    stock=ref['audit']['stock']
    assert d['sources']==m.hashes() and d['lean']==ref['lean']
    assert d['platform'].startswith('Linux-') and 'x86_64' in d['platform']
    n=d['n']
    assert type(n) is int and n>=2 and n%2==0
    assert positive(d['launcher']['ns']) and positive(d['launcher']['bytes'])
    assert re.fullmatch('[0-9a-f]{64}',d['launcher']['sha256'])
    assert set(d['code'])==set(d['config'])==set(d['audit'])==set(m.tasks)
    assert [(r['index'],r['task'],r['arm']) for r in d['rows']]==[
        (i,k,arm) for i,k,order in m.plan(n) for arm in order]
    for k in m.tasks:
        names=b.names(k)
        orders=[order for i,t,order in m.plan(n) if t==k]
        for a,c in [('optimized','direct'),('stockDirect','stockOptimized'),('direct','stockDirect')]:
            assert sum(ls.index(a)<ls.index(c) for ls in orders)==n//2
        assert set(d['code'][k])==set(d['config'][k])==set(d['audit'][k])==set(m.arms)
        for arm in m.arms:
            mode=m.arm_code(arm)
            code=d['code'][k][arm]
            assert code==m.generate(mode,b.goal(k))
            assert code==d['code'][k]['direct' if mode=='direct' else 'optimized']
            assert not re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|skipKernelTC)\b|#time',code)
            assert code.count('theorem measured :')==len(names)
            if mode=='direct':
                assert code.count(':= by decide +kernel')==len(names) and code==b.generate(mode,b.goal(k))
            elif k not in ('Mersenne','GCD','Combined'):
                assert code==m.bridges.old.generate(mode,b.goal(k))
            else:
                old=m.bridges.old.generate(mode,b.goal(k))
                assert code[code.index('namespace Item'):] == old[old.index('namespace Item'):]
            expected=prior.expected_setup(code) if '\nimport all Init.' in code else None
            assert d['config'][k][arm]==expected
            a=d['audit'][k][arm]
            prior.audit(a,names)
            assert a==d['audit'][k]['stockDirect']
            assert a['types']=={name:stock['types'][name] for name in names}
            assert a['log'].splitlines()==[line for line in stock['log'].splitlines() if line.split("'")[1] in names]
        direct,fast=[d['code'][k][a] for a in m.arms[:2]]
        assert (direct.split('public section')[0]==fast.split('public section')[0])==(k not in ('Override','GCD'))
        assert fast.startswith(m.definitions(d,k))
        if k=='Override':assert '@[implemented_by' in fast and 'Eq.refl false' in fast
        if k in ('Mersenne','Combined'):
            assert 'Nat.brecOn' in fast and 'Nat.mul base base' in fast and 'Nat.mod' in fast
            body=m.bridges.pair('Mersenne')[0][1]
            assert body[body.index('noncomputable def'):body.index('end TinyVM.Bench')] in fast
        if k in ('GCD','Combined'):
            body=m.bridges.pair('GCD')[0][1]
            assert body[body.index('set_option debug.'):body.index('end TinyVM.Bench')] in fast
    for r in d['rows']:
        code=d['code'][r['task']][r['arm']]
        assert r['rc']==0 and r['code_hash']==b.digest(code) and positive(r['ns'])
        assert 'error:' not in r['log'] and 'sorry' not in r['log']
        assert r['products']['Proof.lean']==len(code.encode())
        for ext in ('olean','olean.private','olean.server','ir','ir.sig'):
            assert positive(r['products']['Proof.'+ext])
    assert len(d['empty'])==2*n and len(d['definitions'])==len(m.tasks)*n
    for ix,r in enumerate(d['empty']):
        i,j=divmod(ix,2)
        assert r['index']==i and r['arm']==('stock','custom')[(i+j)%2] and positive(r['ns'])
    for ix,r in enumerate(d['definitions']):
        i,j=divmod(ix,len(m.tasks))
        k=m.tasks[(i+j)%len(m.tasks)]
        assert (r['index'],r['task'])==(i,k) and positive(r['ns'])
        assert r['code_hash']==b.digest(m.definitions(d,k))
    check_controls(d,stock)
    check_functions(d)
    print('Verified generated source, setup files, build order, module outputs and recorded stock replays.')
    print('Original types and axioms, changed inputs, datatype, arithmetic and rejection controls passed.')
    print(d['lean'].strip(),d['cpu'])
    print('Stock Lean, first clean combined build: %.2fx' % stats(d,'Combined')['stock'])
    print('Task        Direct ms  Optimized ms   First    Median    Faster    Over 3x')
    for k in m.tasks:
        r=stats(d,k)
        a,c=r['stockDirect'],r['stockOptimized']
        ratios=[x/y for x,y in zip(a,c,strict=True)]
        print(f"{k:10} {a[0]:10.3f} {c[0]:12.3f}  {r['stock']:6.3f}x   "
              f"{median(a)/median(c):6.3f}x   {sum(x>1 for x in ratios):2}/{n}     "
              f"{sum(x>3 for x in ratios):2}/{n}")
    print('Optional custom launcher, compile and link %.3f ms'%(d['launcher']['ns']/1e6))
    print('Task       First direct/opt ms   First    Median   Over 3x   With tool*  Defs ms')
    for k in m.tasks:
        r=stats(d,k)
        print(f"{k:10} {r['direct'][0]:9.3f} {r['optimized'][0]:9.3f}  {r['first']:6.3f}x   "
              f"{r['central']:6.3f}x   {r['above']:2}/{n}     "
              f"{r['with_tool']:6.3f}x    {r['definitions']:7.3f}")
    print('* Stock direct / (custom launcher compilation and link + first optimized project build)')
    print('Pair counts and worst direct / optimized, first included. No observations trimmed.')
    for k in m.tasks:
        r=stats(d,k)
        fields=[]
        for a,c in [('stockDirect','stockOptimized'),('direct','optimized')]:
            ratios=[x/y for x,y in zip(r[a],r[c],strict=True)]
            fields.append(f"{sum(x>1 for x in ratios)}/{n} faster, min {min(ratios):.4f}x, median times {median(r[a])/median(r[c]):.4f}x")
        print(k,'stock',fields[0],'custom',fields[1])
    print('Stock optimized / custom optimized, using medians with identical source')
    for k in m.tasks:
        print(f"{k:10} {stats(d,k)['stock_vs_tool']:.4f}x")
    for arm in ('stock','custom'):
        print('Empty module',arm,median(r['ns']/1e6 for r in d['empty'] if r['arm']==arm),'ms')


if __name__=='__main__':
    data=json.loads(Path(sys.argv[1]).read_text())
    verify(data)
    if len(sys.argv)>2:
        with Path(sys.argv[2]).open(newline='') as f:
            assert list(csv.reader(f))==list(csv_rows(data))
        print('CSV matches all measurements.')
