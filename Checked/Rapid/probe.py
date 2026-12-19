"""Development probes for the stock compiler. These are not project timings."""
from pathlib import Path
import sys,os,json,subprocess,tempfile,statistics,time,resource,re
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'Scalar'))
import study as old
b=old.b
def run(root,s,env={},flags=[],prof=False):
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp)
        (d/'Proof.lean').write_text(s)
        params=dict(os.environ,LEAN_PATH=tmp)
        params.update(env)
        cmd=[root/'bin/lean',*flags,*b.flags]
        if prof:cmd.insert(1,'-Dprofiler=true')
        t=time.perf_counter_ns()
        try:res=subprocess.run(cmd,env=params,cwd=d,capture_output=True,timeout=9,text=True)
        except subprocess.TimeoutExpired:return ['timeout',None]
        t=time.perf_counter_ns()-t
        log=res.stdout+res.stderr
        if res.returncode or not (d/'Proof.olean').is_file() or 'sorry' in log:return ['error '+str(res.returncode)+' '+log[:420],None]
        return [log if prof else '',t/1e6]
def edits(k,s):
    yield 'base',s,[]
    yield 'lean_opts',s,['-Dbootstrap.genMatcherCode=false','-DgenSizeOf=false','-Dcleanup.letToHave=false','-DautoImplicit=false']
    if k in ('Tree','SHA-256','Adder'):
        yield 'gen',s,['-DgenSizeOf=false','-Dbootstrap.genMatcherCode=false']
        yield 'nonpublic',s.replace('public section','public section\nset_option pp.proofs false').replace('public import','import'),[]
    if k=='SHA-256':
        opt=s.replace("Nat.mod_mod, Nat.reducePow","Nat.mod_mod, UInt32.reduceSub, UInt32.reduceToNat, Nat.reducePow")
        for lab,variant in [('implicit',s.replace('-implicitDefEqProofs','+implicitDefEqProofs')),('const',opt),('once',s.replace('-dsimp','-dsimp +singlePass')),('noTuple',re.sub(r', Checked.Tuple8.lower,.*?, \(@Checked.ColdBytes.count_eq Nat\)',', (@Checked.ColdBytes.count_eq Nat)',s).replace('(@Checked.ColdBytes.count_eq (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat))','(@Checked.ColdBytes.count_eq (UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32))')),('noZeta',s.replace('-dsimp','-dsimp -zeta')),('noIota',s.replace('-dsimp','-dsimp -iota')),('noreduce',s.replace('Nat.reducePow, Nat.reduceMod, ','')),('noTupleSimp',re.sub(r', rotateNat0,.*?, \(@Checked.ColdBytes.count_eq Nat\)',', Prod.fst, Prod.snd, (@Checked.ColdBytes.count_eq Nat)',s)),('noFmt',s.replace(', Checked.Format2.fmtEqDef, Checked.Format2.literal0, Checked.Format2.literal1',''))]:
            yield lab,variant,[]
    if k=='Adder':
        yield 'minimal',re.sub(r'^public import Init.(Data.BitVec.(Bitblast|Package)|Ext)\n','',s,flags=re.M),[]
    if k=='Mersenne':
        yield 'tight',s.replace('BEq.beq','Nat.beq'),[]
def main():
    root=old.install.configure()
    d={}
    empty='module\nprelude\n'
    modes={'default':{},'thread':dict(LEAN_MAIN_USE_THREAD='0'),'alloc':dict(MIMALLOC_ARENA_EAGER_COMMIT='1',MIMALLOC_ALLOW_THP='1')}
    for k in ['Empty','Override','GCD','Mersenne','Tree','Adder','SHA-256']:
        s=old.generate('cold',b.goal(k)) if k!='Empty' else empty
        data=d[k]={}
        variants=[(lab,s,[],env) for lab,env in modes.items()] if k in ('Empty','Override') else [(lab,v,flags,{}) for lab,v,flags in edits(k,s)]
        for i in range(6 if k in ('Empty','Override') else 2):
            for lab,v,flags,env in variants[::(-1 if i%2 else 1)]:
                el=data.setdefault(lab,dict(ms=[]))
                if el.get('error'):continue
                msg,t=run(root,v,env,flags)
                if msg:el['error']=msg;print('FAIL',k,lab,msg[:128],flush=True)
                else:el['ms'].append(t)
        if k in ('Empty','Tree','Adder','SHA-256','GCD','Mersenne'):
            data['profile']=run(root,s,prof=True)[0]
        print('Times',k,[(lab,round(statistics.median(el['ms']),1)) for lab,el in data.items() if lab!='profile' and el['ms']],flush=True)
        Path(sys.argv[1]).write_text(json.dumps(d,indent=2))
if __name__=='__main__':main()
