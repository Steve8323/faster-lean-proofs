"""Functional test on stock Lean before timing the two launchers."""
import study as s
import json,sys
from pathlib import Path
def main():
    b=s.b
    root=s.install.configure()
    d=dict(equivalence={},code={},config={},definitions=[],controls={})
    s.check_functions(d,root)
    for k in s.tasks:
        with b.stage(b.goal(k)) as (base,files):
            p=base/'optimized'
            p.mkdir()
            row,src,config=b.build(p,['perl',s.frontend,'cold',root,*files],root)
            d['code'][k]=dict(optimized=src,direct=s.generate('direct',b.goal(k)))
            d['config'][k]=dict(optimized=config)
            print('Built',k,round(row['ns']/1e6,2),flush=True)
    s.probe(d,root,0)
    for label,code,names,ok in s.control_inputs(d):
        if label not in ('original','changed-cold'):continue
        with s.tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp)
            (p/'Proof.lean').write_text(code)
            rc,_,msg=b.timed([root/'bin/lean',*b.flags],p)
            assert rc==0 and 'sorry' not in msg,(label,msg[:600])
            d['controls'][label]=b.audit(p,names)
            print(label,d['controls'][label]['log'])
    Path(sys.argv[1]).write_text(json.dumps(d))
if __name__=='__main__':main()
