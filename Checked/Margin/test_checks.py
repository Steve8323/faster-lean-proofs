"""Mutate copies only. Each damaged receipt must be rejected by the offline verifier."""
import contextlib, copy, io, json
import check, check_override, check_extra
from pathlib import Path

folder=check.base/'results/margin'

def exercise(name,verifier,cases):
    d=json.loads((folder/(name+'.json')).read_text())
    with contextlib.redirect_stdout(io.StringIO()):
        verifier(d)
    for path,value in cases:
        changed=copy.deepcopy(d)
        part=changed
        for key in path[:-1]:
            part=part[key]
        part[path[-1]]=value
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                verifier(changed)
        except AssertionError:
            continue
        raise AssertionError(f'accepted corrupt {name} at {path}')
    print(name, len(cases), 'mutations rejected')

exercise('suite',check.verify,[
    (('rows',0,'rc'),1), (('rows',1,'ms'),0), (('rows',0,'hash'),'0'*64),
    (('rows',1,'bytes'),0), (('rows',0,'index'),7), (('rows',0,'cmd',3),'direct'),
    (('rows',1,'times',5),-1), (('audit','stock','types','Item1.measured'),'Lean.Expr.app'),
    (('audit','cold','log'),"fake"), (('code','direct'),'by sorry'),
    (('audit','direct','replay'),''), (('sources','BroadAlgDefs.lean'),''),
    (('sources','Member.txt'),'-- stale'), (('sources','bundle.py'),'-- stale'),
    (('variant',),'warm'), (('sources','Law.txt'),'-- stale'), (('rows',0,'artifacts','Proof.olean.private'),0),
    (('audit','direct','log'),'bad dependencies'),(('rows',1,'artifacts','Proof.lean'),1)])
exercise('control',check_override.verify,[
    (('rows',0,'i'),1), (('rows',0,'rc'),1), (('negative','rc'),0), (('negative','code'),''),
    (('code','same'),'import Foo'),(('audit','cold','log'),'')])
s=json.loads((folder/'suite.json').read_text())
o=json.loads((folder/'original.json').read_text())
t=json.loads((folder/'transfer.json').read_text())
e=json.loads((folder/'examples.json').read_text())
exercise('transfer',lambda d:check_extra.check_all(s,o,e,d),[
    (('rows',0,'rc'),1), (('rows',1,'hash'),'x'), (('rows',1,'audit','log'),'')])
exercise('examples',lambda d:check_extra.check_all(s,o,d,t),[
    (('rows',0,'rc'),1), (('rows',2,'rc'),0), (('rows',4,'log'),''),
    (('rows',0,'hash'),'0'*64)])
