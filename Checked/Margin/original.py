"""Check the emitted proof suffix again against every original definition, without pruning."""
from pilot import *
from audit import audit
s=json.loads(Path(sys.argv[1]).read_text())
assert __debug__
plain=s['code']['direct'].split('namespace Item0',1)[0].rstrip()
fast=s['code']['cold']
assert fast.startswith(plain)
text='\n'.join(s['sources'][n+'.lean'] for n in inputs)+'\n'+fast[len(plain):]
with tempfile.TemporaryDirectory(dir=D) as tmp:
    p=Path(tmp)
    (p/'Proof.lean').write_text(text)
    r=sp.run(['lean','-M4800','-j1','-DElab.async=false','-o','Proof.olean','Proof.lean'],cwd=p,env=dict(os.environ,LEAN_PATH=tmp,LEAN_NUM_THREADS='1',LEAN_IMPORT_WORKERS='1'),text=True,capture_output=True)
    log=r.stdout+r.stderr
    assert r.returncode==0 and 'sorry' not in log,log[:700]
    a=audit(p)
    assert a['types']==s['audit']['stock']['types']
    result=dict(hash=hashlib.sha256(text.encode()).hexdigest(),src=Path(__file__).read_text(),rc=r.returncode,log=log,audit=a)
    Path('original.json').write_text(json.dumps(result,indent=2))
    print('ORIGINAL DEFINITIONS REPLAYED')
