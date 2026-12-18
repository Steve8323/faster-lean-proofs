"""Offline source, timing, identity, dependency and replay-log checks. No Lean work."""
from pathlib import Path
import hashlib, json, math, re, sys
from statistics import median
from bundle import generate, strip_comments

here = Path(__file__).resolve().parent
base = here.parent
src = base.parent / "TinyVM" / "source" / "TinyVM"
inputs = [base / 'Control.lean'] + [src / f'{n}.lean' for n in ('BroadAlgDefs','BenchDefs','SHA256')]
goals = base / 'DirectSeven.lean'
labels = ['CRC-32', 'SHA-256', 'Tree', 'Adder', 'Mersenne', 'GCD', 'Override']
rules = ['ColdBytes.lean','ColdWords.lean','Circuit.lean','Law.txt','Member.txt']
drivers = ['bundle.py','confirm.py','pilot.py','audit.py']
standard = {'Classical.choice','Quot.sound','propext'}
def digest(s):
    return hashlib.sha256(s.encode()).hexdigest()

def tokens(s):
    # Preserve literal contents, operators, words, punctuation and the order of tokens.
    return re.findall(r'"(?:[^"\\]|\\.)*"|[\w!?]+|[^\s\w]', strip_comments(s))

def ordered(n):
    for i in range(n):
        group = ['cold','direct'] if i % 2 == 0 else ['direct','cold']
        if i == 0: group.append('stock')
        if i == n-1: group.insert(0,'stock')
        for k in group: yield (i,k)

def verify(d):
    if not __debug__: raise RuntimeError('Checks require Python assertions')
    assert d['variant']=='standard' and 'version 4.36.0,' in d['lean']
    print(d['lean'].strip(), d['cpu'].strip(), d['platform'], sep='\n')
    n, rows, files = d['n'], d['rows'], d['sources']
    assert n>=2 and [(r['index'],r['arm']) for r in rows]==list(ordered(n))
    for f in drivers + rules:
        assert files[f]==(here / f).read_text(), f
    for f in inputs+[goals,base/'Circuit.lean']:
        assert tokens(files[f.name])==tokens(f.read_text()), f
    names = [f'Item{i}.measured' for i in range(7)]
    target = d['audit']['stock']['types']
    assert set(target)==set(names) and all(t.startswith('Lean.Expr.app') for t in target.values())
    assert set(d['audit'])==set(d['code'])=={'cold','direct','stock'}
    for k,code in d['code'].items():
        rebuilt = generate([files[f.name] for f in inputs],files[goals.name],k)
        assert code==rebuilt
        local = generate([f.read_text() for f in inputs],goals.read_text(),k)
        assert tokens(local)==tokens(code), k
        assert not re.search(r'\b(axiom|sorry|admit|native_decide|unsafe|skipKernelTC)\b',strip_comments(code))
        assert strip_comments(files['Control.lean']).strip() in code
        a=d['audit'][k]
        assert a['types']==target and a['replay'].strip()=='replaying Proof'
        assert a['log']==d['audit']['stock']['log'], 'different axiom list for '+k
        for t in names:
            deps=re.findall("'"+re.escape(t)+r"' depends on axioms: \[([^\]]+)\]",a['log'])
            empty=a['log'].count("'"+t+"' does not depend on any axioms")
            assert len(deps)+empty==1 and (empty or set(deps[0].split(', '))<=standard), (k,t)
    assert d['code']['cold'].startswith(d['code']['direct'].split('namespace Item0')[0].rstrip())
    assert 'trojanFalse 42 = false := Eq.refl false' in d['code']['cold']
    assert d['code']['direct'].count(':= by decide +kernel')==7
    assert 'import Init.Data.BitVec.Package' in d['code']['direct']
    assert 'namespace Checked.Translate' in d['code']['cold']
    assert 'namespace Checked.Format' in d['code']['cold']
    assert 'namespace Checked.Tuple' in d['code']['cold']
    for r in rows:
        k=r['arm']
        assert r['variant']=='standard' and r['rc']==0 and r['bytes']>0
        assert r['hash']==digest(d['code'][k])
        artifacts=r['artifacts']
        assert artifacts['Proof.lean']==len(d['code'][k].encode())
        assert artifacts['Proof.olean']==r['bytes']
        if k!='stock':
            assert artifacts['Proof.olean.private']>0 and artifacts['Proof.olean.server']>0
            assert artifacts['Proof.ir']>0
        assert 'sorry' not in r['log'] and 'error:' not in r['log']
        assert r['cmd'][1]=='-B' and Path(r['cmd'][2]).name=='bundle.py' and r['cmd'][3:5]==[k,'standard']
        assert list(map(lambda x:Path(x).name,r['cmd'][5:]))==[p.name for p in [goals]+inputs]
        assert r['times']==list(map(int,re.findall(r'time: (\d+)ms',r['log'])))
        assert len(r['times'])==7 and all(t>=0 for t in r['times'])
        assert math.isfinite(r['ms']) and 0<sum(r['times'])<=r['ms']+7
    print('Verified source tokens, emitted code, commands, matching types and per-theorem axioms, replay logs, build rows.')
    def group(k): return {r['index']:r for r in rows if r['arm']==k}
    for k in ['direct','stock','cold']:
        print(k, 'wall ms', [round(r['ms'],3) for r in group(k).values()])
    for k in ['direct','stock']:
        a,b=group(k),group('cold')
        x=[r['ms'] for r in a.values()]
        y=[b[i]['ms'] for i in a]
        ratios=[u/v for u,v in zip(x,y)]
        print(k, 'over cold', [round(v,4) for v in ratios])
        print(f'lowest pair {min(ratios):.4f}x, max {max(ratios):.4f}x, slowest optimized vs fastest direct {min(x)/max(y):.4f}x')
        print(f'first {x[0]:.3f} / {y[0]:.3f} = {ratios[0]:.4f}x, median {median(x):.3f} / {median(y):.3f} = {median(x)/median(y):.4f}x, median ratio {median(ratios):.4f}x, total {sum(x)/sum(y):.4f}x, at least 3x {sum(v>=3 for v in ratios)}/{len(a)}')
        for j,label in enumerate(labels+['Other wall time']):
            def read(r): return r['times'][j] if j<7 else r['ms']-sum(r['times'])
            l=[read(a[i]) for i in a]
            r=[read(b[i]) for i in a]
            print(f'{label:16}  {median(l):8.2f} / {median(r):8.2f} ms   wins/ties/losses {sum(u>v for u,v in zip(l,r))}/{sum(u==v for u,v in zip(l,r))}/{sum(u<v for u,v in zip(l,r))}')
if __name__=='__main__':
    verify(json.loads(Path(sys.argv[1] if len(sys.argv)>1 else base/'results/margin/suite.json').read_text()))
