"""Generate an isolated Boolean equality check in the small Init dialect."""
from pathlib import Path
import re, sys, os
from bundle import generate,header

def compile_bool(arm,defs,query):
    if arm not in ['direct','same','cold']: raise ValueError(arm)
    code=generate(defs,query,'direct' if arm=='direct' else 'cold')
    if arm!='direct' and not re.search(r' := Eq\.refl (true|false)$',code,re.M):
        raise ValueError('expected a simple Boolean comparison')
    lib='Init.Notation' if arm=='cold' else 'Init.Tactics'
    assert code.startswith(header)
    code=code[len(header):]
    return 'prelude\nimport '+lib+'\n'+code

if __name__=='__main__':
    arm,query,*defs=sys.argv[1:]
    code=compile_bool(arm,[Path(f).read_text() for f in defs],Path(query).read_text())
    if Path('Proof.olean').exists() or Path('Proof.lean').exists(): raise FileExistsError('output directory is not empty')
    Path('Proof.lean').write_text(code)
    os.execvp('lean',['lean','-M4800','-j1','-DElab.async=false','-o','Proof.olean','Proof.lean'])
