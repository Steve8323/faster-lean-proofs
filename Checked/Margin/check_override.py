"""Verify balanced same-host comparisons, a rejected false answer, and replay receipts."""
import sys,json,itertools,math,re
from pathlib import Path
from statistics import mean,median
from mini import compile_bool
from check import base,here,goals,tokens

def verify(d):
    if not __debug__: raise RuntimeError('Python assertions are required')
    order=['cold','direct','same']
    orders=list(itertools.permutations(order))
    assert [(r['i'],r['arm']) for r in d['rows']]==[(i,k) for i in range(36) for k in orders[i%6]]
    for f in ['mini.py','control.py','bundle.py','mini_audit.py']:
        assert d['src'][f]==(here/f).read_text(), f
    assert tokens(d['control'])==tokens((base/'Control.lean').read_text())
    query=goals.read_text()
    assert tokens(d['query'])==tokens(query[query.index('namespace Item6'):])
    wall={}
    for k in order:
        assert d['code'][k]==compile_bool(k,[d['control']],d['query'])
        a=d['audit'][k]
        assert a['types']==d['audit']['direct']['types'] and set(a['types'])=={'Item6.measured'}
        assert a['types']['Item6.measured'].startswith('Lean.Expr.app')
        assert 'replaying Proof' in a['replay'] and "'Item6.measured' does not depend on any axioms" in a['log']
        rr=[r for r in d['rows'] if r['arm']==k]
        for r in rr:
            assert r['rc']==0 and r['size']>0 and math.isfinite(r['ms']) and r['ms']>0
            assert len(re.findall(r'time: (\d+)ms',r['log']))==1 and 'sorry' not in r['log']
        wall[k]=[r['ms'] for r in rr]
        print(f'{k}: {median(wall[k]):.3f} ms median, {mean(wall[k]):.3f} ms mean')
    for k in ['cold','same']:
        ratios=[a/b for a,b in zip(wall['direct'],wall[k])]
        print(f"{k}: {median(wall['direct'])/median(wall[k]):.4f}x medians, {sum(wall['direct'])/sum(wall[k]):.4f}x total, {sum(r>1 for r in ratios)}/36 wins")
    bad=d['negative']
    assert bad['rc']!=0 and 'error:' in bad['log'] and 'trojanFalse 42 = true := Eq.refl true' in bad['code']
    assert d['code']['cold'].replace('Init.Notation','Init.Tactics')==d['code']['same']
    print('Verified comparisons, replay logs, type and axiom equality, and rejection of the native answer.')
if __name__=='__main__':
    verify(json.loads(Path(sys.argv[1] if len(sys.argv)>1 else base/'results/margin/control.json').read_text()))
