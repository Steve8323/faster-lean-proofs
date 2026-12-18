from pilot import *
def audit(d):
    lines=['import Proof','import Lean.Elab.Command','open Lean']
    names=['Item%d.measured'%i for i in range(7)]
    for n in names:
        lines.extend(['#print axioms '+n,'run_cmd do','  let ci ← getConstInfo '+chr(96)+n,'  IO.FS.writeFile "'+n+'.txt" (reprStr ci.type)'])
    (d/'Audit.lean').write_text('\n'.join(lines)+'\n')
    def check(command):
        r=sp.run(command,cwd=d,env=dict(os.environ,LEAN_PATH=str(d)),stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
        if r.returncode: raise ValueError(r.stdout[:700])
        return r.stdout
    log=check(['lean','-M4800','-j1','-DElab.async=false','Audit.lean'])
    for n in names:
        deps=re.findall("'"+re.escape(n)+r"' depends on axioms: \[([^\]]+)\]",log)
        assert "'"+n+"' does not depend on any axioms" in log or (len(deps)==1 and set(deps[0].split(', '))<={'propext','Classical.choice','Quot.sound'}),log
    types={n:(d/(n+'.txt')).read_text() for n in names}
    replay=check(['leanchecker','-v','Proof'])
    assert 'replaying Proof' in replay,replay
    return dict(types=types,log=log,replay=replay)
if __name__=='__main__':
    for arg in sys.argv[1:]:
        d=Path(arg).resolve()
        a=audit(d)
        (d/'audit.json').write_text(json.dumps(a))
        print('AUDIT PASS',arg,flush=True)
