"""Reconstruct additional controls and verify the retest logs offline."""
from check import base, digest, generate, here, inputs, standard
import json, re
from pathlib import Path
import argparse

def check_deps(a,names):
    assert set(a['types'])==set(names) and 'replaying Proof' in a['replay']
    for t in names:
        deps=re.findall("'"+re.escape(t)+r"' depends on axioms: \[([^\]]+)\]",a['log'])
        empty=a['log'].count("'"+t+"' does not depend on any axioms")
        assert len(deps)+empty==1 and (empty or set(deps[0].split(', '))<=standard)

def check_all(d,all_src,examples,transfer):
    if not __debug__: raise RuntimeError("Use Python with assertions enabled")
    source=d['code']['direct'].split('namespace Item0',1)[0].rstrip()
    cold=d['code']['cold']
    assert cold.startswith(source)
    restored='\n'.join(d['sources'][p.name] for p in inputs)+'\n'+cold[len(source):]
    assert digest(restored)==all_src['hash'] and all_src['rc']==0 and 'sorry' not in all_src['log']
    assert all_src['src']==(here/'original.py').read_text()
    assert all_src['audit']['types']==d['audit']['stock']['types']
    assert all_src['audit']['log']==d['audit']['stock']['log']
    check_deps(all_src['audit'],d['audit']['stock']['types'].keys())
    print('All seven generated proofs rechecked with every original definition and with executable generation enabled.')
    assert examples['src']==(here/'examples.py').read_text()
    a,b,c,u,v=examples['rows']
    assert [a['arm'],b['arm'],c['arm']]==['cold','direct','negative']
    assert a['audit']['types']==b['audit']['types']
    assert [u['arm'],v['arm']]==['reverse_direct','reverse_cold']
    for r in [a,b,c,u,v]:
        query=examples['query']
        if r==u or r==v:
            query=query.replace('scatter 8 = 9','scatter 8 = 8')
            assert r['rc']!=0 and 'error:' in r['log']
        elif r==c:
            query=query.replace('advance 19 = 19','advance 19 = 18')
            assert r['rc']!=0 and 'error:' in r['log']
        else:
            assert r['rc']==0 and 'sorry' not in r['log']
            check_deps(r['audit'],['word','empty','read','divides','equal','reverse'])
        assert r['hash']==digest(generate([examples['defs']],query,'direct' if r in [b,u] else 'cold'))
    print('Six independent examples replayed with matching types. All three incorrect array proofs failed.')

    from transfer import transform
    assert transfer['src']==(here/'transfer.py').read_text()
    ds,query=transform(d['sources'])
    assert all(x in query for x in ['checkPrefix 37','trick 0','^ 20','^ 15','^ 5'])
    assert 'validateTree 71' in ds[1] and '[:31]' in ds[1]
    assert 'readString "lemons"' in ds[3] and 'readString "Lean"' in ds[3]
    assert [r['arm'] for r in transfer['rows']]==['cold','stock']
    names=[f'Item{i}.newGoal' for i in range(7)]
    for r in transfer['rows']:
        assert r['rc']==0 and 'sorry' not in r['log'] and 'error:' not in r['log']
        code=generate(ds,query,r['arm'])
        assert r['hash']==digest(code)
        if r['arm']=='cold':
            for snippet in ['Changed.BroadAlg.validateTree.populate.allInserted','trick 0 = false := Eq.refl false',
                            'Changed.Bench.addPrefix','Changed.SHA256.testHashes','Changed.BroadAlg.checkStreams',
                            'Changed.SHA256.readBytes data = (lowered data h).val',
                            'Checked.Tuple8.lower','Checked.Translate','Checked.Format',
                            'Changed.SHA256.ResultWords.showWords','Changed.SHA256.spinWord']:
                assert snippet in code
        check_deps(r['audit'],names)
        baseline=transfer['rows'][1]['audit']
        assert r['audit']['types']==baseline['types'] and r['audit']['log']==baseline['log']
    print('Seven renamed proofs with six changed workloads replayed with identical theorem types and per-goal axiom lists.')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('results',type=Path,default=base/'results/margin',nargs='?')
    args=p.parse_args()
    check_all(*(json.loads((args.results/(k+'.json')).read_text()) for k in ('suite','original','examples','transfer')))
