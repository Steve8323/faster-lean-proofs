"""Untimed transfer controls. Rebuild all conclusions after changing names and operands."""
from pilot import *
from bundle import generate
from mini_audit import audit
changes={'Digest':'ResultWords','hexWord64':'renderWord','toHex':'showWords','hashString':'readString','hashBytes':'readBytes','rotr32':'spinWord','TinyVM':'Changed','checkBst':'validateTree','checkBst300':'testTree','BST':'SearchNode','build':'populate',
         'insert':'adjoin','mem':'containsKey','leaf':'tip','node':'branch',
         'checkKoggeStone64':'checkPrefix','koggeStoneAdd64':'addPrefix',
         'checkNistVectors':'testHashes','checkCrc32Equiv':'checkStreams',
         'wfGcd':'euclidean','trojanFalse':'trick','evilTrue':'impl','measured':'newGoal',
         'checkMersenne127':'powers','testPayload128':'inputData','crc32Table':'words'}
def rename(code):
    for x,y in changes.items():
        code=re.sub(r'\b'+x+r'\b',y,code)
    return code

def transform(sources):
    ds=[rename(sources[f+'.lean']) for f in inputs]
    ds[1]=ds[1].replace('validateTree 300','validateTree 71').replace('[:128]','[:31]').replace('emptyWithCapacity 128','emptyWithCapacity 31')
    for old,new in [('abc','lemons'),('','Lean')]:
        ds[3]=ds[3].replace('readString "'+old+'"','readString "'+new+'"')
        ds[3]=ds[3].replace(hashlib.sha256(old.encode()).hexdigest(),hashlib.sha256(new.encode()).hexdigest())
    assert 'readString "lemons"' in ds[3] and 'readString "Lean"' in ds[3]
    query=rename(sources['DirectSeven.lean']).replace('checkPrefix 500','checkPrefix 37').replace('trick 42','trick 0')
    query=query.replace('^ 200','^ 20').replace('^ 150','^ 15').replace('^ 50','^ 5')
    assert 'validateTree 71' in ds[1] and '[:31]' in ds[1] and 'trick 0' in query and '^ 15' in query
    return ds,query

if __name__=='__main__':
    names=['Item%d.newGoal'%i for i in range(7)]
    ds,query=transform(json.loads(Path(sys.argv[1]).read_text())['sources'])
    o={'src':Path(__file__).read_text(),'rows':[]}
    for arm in ['cold','stock']:
        code=generate(ds,query,arm)
        with tempfile.TemporaryDirectory(dir=D) as tmp:
            p=Path(tmp)
            (p/'Proof.lean').write_text(code)
            r=sp.run(['lean','-j1','-M4800','-DElab.async=false','-o','Proof.olean','Proof.lean'],cwd=p,env=dict(os.environ,LEAN_PATH=tmp),capture_output=True,text=True)
            log=r.stdout+r.stderr
            assert r.returncode==0 and 'sorry' not in log,log[:600]
            a=audit(p,names)
            if arm=='stock':
                assert a['types']==o['rows'][0]['audit']['types']
                assert a['log']==o['rows'][0]['audit']['log']
            o['rows'].append(dict(arm=arm,rc=r.returncode,log=log,audit=a,hash=hashlib.sha256(code.encode()).hexdigest()))
            print('TRANSFER PASS',arm,flush=True)
    Path('transfer.json').write_text(json.dumps(o,indent=2))
