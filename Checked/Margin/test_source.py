"""Fast checks of source-only rule choice, module separation and input errors."""
from check import base, inputs, goals, here
from bundle import generate
from mini import compile_bool
import json, re

cases=json.loads((base/'results/margin/examples.json').read_text())
original=[p.read_text() for p in inputs]
q=goals.read_text()
for mode in ['stock','direct','cold']:
    text=generate(original,q,mode)
    assert text.count('#time theorem measured :')==7
    assert '@[implemented_by evilTrue]' in text
    assert 'noncomputable def trojanFalse' not in text and 'noncomputable def evilTrue' not in text
    assert ('def mergeSort ' in text)==(mode=='stock')
    assert ('noncomputable def checkNistVectors' in text)==(mode!='stock')
    assert ('Checked.Member.' in text)==(mode=='cold')

tiny=cases['defs']
for x,y in [('multiples','repeatFactor'),('advance','scanSteps'),('scatter','reversePass'),('common','euclid0'),('agrees','doubled')]:
    tiny=tiny.replace(x,y)
    cases['query']=cases['query'].replace(x,y)
out=generate([tiny],cases['query'])
for term in ['DemoCold.reversePass','DemoCold.repeatFactor','theorem equal : doubled 123','euclid0 ((3 : Nat)','Eq.refl true','packedUpdate']:
    assert term in out,term
assert 'Checked.Member.' not in out and 'Checked.Circuit' not in out
for bad in ['axiom bad : False','def bogus : False := by sorry','def bogus : False := by native_decide']:
    try:generate([tiny+'\n'+bad+'\n'],cases['query'])
    except ValueError:pass
    else:raise AssertionError('unexpected acceptance')
control=(base/'Control.lean').read_text()
query=q[q.index('namespace Item6'):]
assert 'Eq.refl false' in compile_bool('cold',[control],query)
assert 'by decide +kernel' in compile_bool('direct',[control],query)
print('Source checks passed on all three builds, renamed operators, isolated comparison, unsupported inputs and unused definitions.')

# The same general-purpose source pass must discover operators under fresh names.
changes={'TinyVM':'Changed','checkBst':'validateTree','BST':'SearchNode','build':'populate',
         'insert':'adjoin','mem':'containsKey','leaf':'tip','node':'branch',
         'checkKoggeStone64':'checkPrefix','koggeStoneAdd64':'addPrefix',
         'checkNistVectors':'testHashes','checkCrc32Equiv':'checkStreams',
         'wfGcd':'euclidean','trojanFalse':'trick','evilTrue':'impl','measured':'newGoal'}
def rename(code):
    for x,y in changes.items():
        code=re.sub(r'\b'+x+r'\b',y,code)
    return code
renamed=generate(list(map(rename,original)), rename(q))
assert 'Changed.BroadAlg.validateTree.populate.allInserted' in renamed
assert 'Changed.BroadAlg.SearchNode.containsKey' in renamed
assert 'Changed.BroadAlg.SearchNode.adjoin' in renamed
assert 'trick 42 = false := Eq.refl false' in renamed
assert 'Changed.Bench.addPrefix' in renamed and 'Checked.Circuit.add' in renamed
assert 'Changed.SHA256.testHashes' in renamed and 'packedUpdate' in renamed
assert 'Changed.BroadAlg.checkStreams' in renamed and 'Checked.Reduce.fold' in renamed
assert 'euclidean (((2 : Nat)' in renamed
for f in ['bundle.py','Law.txt','Member.txt','ColdBytes.lean','ColdWords.lean','Circuit.lean','mini.py']:
    src=(here/f).read_text()
    assert not any(x in src for x in ['TinyVM','checkBst','checkNistVectors','checkCrc32Equiv','trojanFalse','checkKoggeStone64','checkMersenne127','wfGcd','perf_counter','suite.json'])
assert 'Checked.Tuple8.lower' in renamed and 'Checked.Format' in renamed
assert 'Changed.SHA256.hashBytes data = (lowered data h).val' in renamed
assert 'Checked.Translate' in renamed and 'theorem universal' in renamed
assert 'Checked.Translate' not in out
print('Verified name-independent proof selection for renamed source, without compiling Lean.')
