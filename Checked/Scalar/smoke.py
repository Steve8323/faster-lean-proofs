from bridges import *
import tempfile,json
def main():
    root=old.install.configure()
    d={}
    for k,s,names,ok in checks():
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp)
            (p/'Proof.lean').write_text(s)
            rc,t,msg=b.timed([root/'bin/lean',*b.flags],p)
            print(k,rc,msg[:330],flush=True)
            d[k]=dict(ns=t,rc=rc,log=msg,hash=b.digest(s))
            if rc==0 and ok and 'sorry' not in msg:
                d[k]['audit']=b.audit(p,names)
    for k in ('Mersenne','GCD','Override','Combined'):
        with b.stage(b.goal(k)) as (base,files):
            p=base/'optimized'
            p.mkdir()
            rc,t,msg=b.timed(['perl',here/'prepare.pl','cold',root,*files],p)
            print('build',k,rc,round(t/1e6,2),msg[:300],flush=True)
            d[k]=dict(rc=rc,ns=t,log=msg)
            if rc==0 and 'sorry' not in msg:
                d[k]['audit']=b.audit(p,b.names(k))
                print(d[k]['audit']['log'])
    Path(sys.argv[1]).write_text(json.dumps(d))
if __name__=='__main__':main()
