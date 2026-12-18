import sys,tempfile,os,subprocess as sp, json, statistics
from pathlib import Path
folder=Path.cwd()
sys.path[:0]=[str(folder/'Checked'/s) for s in ('Start','Launcher')]
import benchmark as b, install
root=install.configure()
results={}
src=(install.here/'Driver.lean').read_text()
slim='\n'.join(l for l in src.splitlines() if not l.startswith(('import Lean.Meta.Tactic.Grind.', 'import Lean.Elab.Deriving'))).replace('setBool `linter.all false','setBool `linter.all false |>.setBool `genSizeOfSpec false')
for tag,body in [('Fixed',src),('LeanSlim',slim)]:
 p=folder/tag
 (folder/'variant.lean').write_text(body)
 try: ins=install.install(root,p,folder/'variant.lean')
 except Exception:continue
 results[tag]=dict(install=ins)
 print(tag,ins)
 for task in ['Tree','SHA-256','Combined','CRC-32','Adder','GCD','Override','Mersenne','Empty']:
  with b.stage(b.goal(task) if task!='Empty' else '') as (wd,files):
   for arm in (['cold','direct'] if task in ('Adder','Tree','SHA-256','Override','Mersenne','GCD') and tag=='Fixed' else ['cold']):
    for mode in ([tag,'stock'] if tag=='Fixed' and arm=='cold' else [tag]):
     d=wd/(arm+mode)
     d.mkdir()
     dst=root if mode=='stock' else p
     if task=='Empty':
      (d/'Proof.lean').write_text('module\nprelude\n')
      cmd=[dst/'bin/lean',*b.flags]
     else:cmd=b.command(dst,files,arm)
     rc,ns,msg=b.timed(cmd,d)
     k=mode+task+arm
     print(k,rc,round(ns/1e6,2),msg[:480],flush=True)
     results[tag][k]=[rc,ns,msg[:420]]
     if not rc and mode!='stock' and task!='Empty' and arm=='cold':
      try:
       a=b.audit(d,b.names(task))
       print('audit',k,a['log'].splitlines()[0],b.digest(str(a))[:10],flush=True)
      except Exception as e:print('REPLAY FAILED',str(e)[:330])
     if not rc and task in ('SHA-256','Tree','Adder') and mode=='stock':
      rc,_,msg=b.timed(['lean','-Dprofiler=true','-Dprofiler.threshold=5','--setup=Proof.setup.json',*b.flags],d)
      print('PROFILE',task,rc,msg[-2100:])
Path(sys.argv[1]).write_text(json.dumps(results))
