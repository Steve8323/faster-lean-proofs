from pathlib import Path
import os,sys,subprocess as sp,tempfile,shutil,time,json
from statistics import median
folder=Path.cwd()
sys.path.insert(0,str(folder/'Checked/Start'))
import benchmark as b
root=Path(shutil.which('lean')).parents[1]
os.environ.update(LEAN_SYSROOT=str(root),LEAN_NUM_THREADS='1',LEAN_IMPORT_WORKERS='1')
lib=root/'lib/lean'
src=folder/'Checked/Launcher/Retired.lean'
def build(tag,lean):
 (folder/(tag+'.lean')).write_text(lean)
 for cmd in [['lean','-j1','-c',tag+'.c',tag+'.lean'],['leanc','-O2','-o',tag,tag+'.c',lib/'libinitialize_minimal.a','-no-pie','-Wl,--gc-sections','-Wl,--export-dynamic']]:
  rc,n,msg=b.timed(cmd,folder)
  print(tag,cmd[0],rc,round(n/1e6),msg[:440],flush=True)
  if rc:return False
 return True
tiny=src.read_text()
results={}
for tag,code in [('Original',tiny),('Grind',tiny.replace('open Lean','import Lean.Meta.Tactic.Grind.Normalizer\nopen Lean')),('ElabFull','import Lean.Elab\nimport Lean.Meta\nimport Lean.Compiler\nimport Lean.PrettyPrinter\nopen Lean'+tiny.split('open Lean')[1])]:
 if not build(tag,code):continue
 results[tag]={}
 for task in ['ind','minimal','Tree','SHA-256','Combined','CRC-32','Adder','GCD','Override','Mersenne']:
  if tag=='Original' and task in ['CRC-32','Adder','GCD','Override','Mersenne']:continue
  if task=='ind': s='module\nprelude\npublic import Init.Tactics\npublic section\ninductive Tree where\n | leaf\n | node (l r : Tree)\n'
  elif task=='minimal':s='module\nprelude\n'
  else:s=b.generate('cold',b.goal(task))
  with tempfile.TemporaryDirectory() as td:
   d=Path(td)
   (d/'Proof.lean').write_text(s)
   cmd=[folder/tag,root,'Proof','Proof.lean','Proof.olean']
   rc,ns,msg=b.timed(cmd,d)
   print(tag,task,rc,round(ns/1e6,1),msg[:280],flush=True)
   results[tag][task]=[rc,ns,msg[:300]]
   if rc==0 and task in ['Tree','SHA-256','Combined']:
    try:
     a=b.audit(d,b.names(task))
     print('checked',task,a['log'][:370],flush=True)
    except Exception as e:print(str(e)[:400])
Path(sys.argv[1]).write_text(json.dumps(results))
