from pathlib import Path
import os,sys,tempfile,json,shutil,statistics,re
folder=Path.cwd()
sys.path[:0]=[str(folder/'Checked'/s) for s in ('Start','Launcher')]
import benchmark as b,install,adder
root=install.configure()
dst=folder/'driver'
print(install.install(root,dst))
def variants(k,s):
 yield 'start',s
 if k=='Adder':
  v=adder.transform(s)
  assert v!=s
  yield 'terms',v
  yield 'bits',s[:s.index('theorem carries_bit')]+adder._BITS+s[s.index('end Prefix'):]
 if k=='SHA-256':
  f=s.replace("simp -implicitDefEqProofs -failIfUnchanged only [TinyVM.SHA256.hashBytes","simp -implicitDefEqProofs -failIfUnchanged (disch := assumption) only [TinyVM.SHA256.hashBytes").replace("Nat.sub_zero]\n    simp -implicitDefEqProofs -failIfUnchanged (disch := assumption) only [once","Nat.sub_zero, once")
  g=f.replace("Prod.snd]\n    simp -implicitDefEqProofs -failIfUnchanged only [bytes","Prod.snd, bytes")
  assert f!=s and g!=f
  yield 'fuse',f
  yield 'single',g
  for key,t in [('const',s),('singleconst',g)]:
   yield key,t.replace('Nat.mod_mod, Nat.reducePow','Nat.mod_mod, UInt32.reduceSub, UInt32.reduceToNat, Nat.reducePow')
  yield 'defeq',s.replace('-implicitDefEqProofs','+implicitDefEqProofs')
  yield 'nodeps',s.replace('-implicitDefEqProofs','-implicitDefEqProofs -dsimp')
 if k in ('Mersenne','GCD'):
  end=s.split('theorem measured : ')[1].split(' := by decide')[0].split(' = ')[-1]
  yield 'rfl',s.replace(':= by decide +kernel',':= Eq.refl ('+end+')')
 if k in ('Tree','SHA-256'):
  yield 'aux',s.replace('public section\n','public section\nset_option genSizeOf false\n')
out={}
for k in ['Adder','GCD','Mersenne','Tree','SHA-256']:
 s=b.generate('cold',b.goal(k))
 out[k]={}
 with b.stage(b.goal(k)) as (base,files):
  ds=base/'proof'
  ds.mkdir()
  rc,t,msg=b.timed(b.command(dst,files,'cold'),ds)
  assert not rc,msg
  order=list(variants(k,s))
  for ix in range(3):
   for label,code in order[::(-1 if ix==1 else 1)]:
    el=out[k].setdefault(label,dict(ns=[]))
    if el.get('failed'):continue
    with tempfile.TemporaryDirectory() as tmp:
     d=Path(tmp)
     shutil.copy(ds/'Proof.setup.json',d/'Proof.setup.json')
     (d/'Proof.lean').write_text(code)
     rc,t,msg=b.timed([dst/'bin/lean',*b.flags[:-3],'--setup=Proof.setup.json',*b.flags[-3:]],d)
     print(k,ix,label,rc,round(t/1e6,2),msg[:1000],flush=True)
     if rc or 'sorry' in msg:
      el['failed']=msg[:1600] or str(rc)
      continue
     el['ns'].append(t)
     if ix==0 and label not in ('defeq','nodeps','singleconst','const','aux'):
      a=b.audit(d,b.names(k))
      print('axioms',k,label,a['log'].strip(),b.digest(str(a))[:12],flush=True)
      el['deps']=a['log']
  print(k,'medians',[(n,round(statistics.median(x['ns'])/1e6,2)) for n,x in out[k].items() if x['ns']])
Path(sys.argv[1]).write_text(json.dumps(out))
