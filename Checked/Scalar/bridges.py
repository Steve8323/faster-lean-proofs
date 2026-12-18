"""Independent open-function checks for the numeric lowering and its guard cases."""
import sys
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'Launcher'))
import measure as old
b=old.b
import subprocess
def generate(mode,q,defs=b.inputs):
    with b.stage(q,defs) as (_,files):
        return subprocess.check_output(['perl',here/'prepare.pl',mode,'-',*files],text=True)

other="""namespace Fold
def tally : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a =>
    tally n (a + n)
def valid (limit : Nat) : Bool :=
  tally limit 0 == 45
end Fold
"""
def example(mode,ok):
    truth='true' if ok else 'false'
    return generate(mode,f'open Fold\ntheorem addUp : valid 10 = {truth} := by decide +kernel\n',[other])

def pair(k):
    if k=='fold':
        return [example(a,True).split('open Fold')[0] for a in ['direct','cold']], 'Fold',['tally','valid']
    ns='TinyVM.Bench'
    names=['modPowAux','modPow','checkMersenne127'] if k=='Mersenne' else ['wfGcd']
    return [generate(a,b.goal(k)).split('namespace Item')[0] for a in ['direct','cold']],ns,names

def bridge(k,case='fast'):
    (a,v),ns,fs=pair(k)
    src=v if case!='baseline' else a
    if case=='wrong':
        assert k=='Mersenne' and src.count('Nat.mul base base')==1
        src=src.replace('Nat.mul base base','Nat.add base base')
        fs=fs[:1]
    body=src[src.index('namespace '+ns):].replace(ns,'Other')
    code=a+'\n'+body
    if k=='Mersenne' and case!='wrong':
        # Quantify over the loop and wrapper. Inlining a fixed 512-step loop
        # while comparing two copies of the input can exhaust elaborator fuel.
        # The three equalities compose, without any assumptions on the inputs.
        def layer(text, name, next_name):
            head,rest=text.split('noncomputable def '+name+' ',1)
            return rest.split(':=',1)[1].split(next_name)[0].strip()
        def abstract(text):
            power=layer(text,'modPow','noncomputable def checkMersenne127').replace('modPowAux ','loopFn ')
            test=layer(text,'checkMersenne127','end ').replace('modPow ','powerFn ')
            return (f'(fun (base exp m : Nat) => {power})', '(\n    '+test.replace('\n  ','\n    ')+')')
        x,u=abstract(a)
        y,v=abstract(src)
        code+=f"""theorem eq_modPowAux : {ns}.modPowAux = Other.modPowAux := by rfl'
theorem eq_modPow (loopFn : Nat → Nat → Nat → Nat → Nat → Nat) :
  {x} = {y} := by rfl'
theorem eq_checkMersenne127 (powerFn : Nat → Nat → Nat → Nat) :
  {u} = {v} := by rfl'
"""
        return code,['eq_'+f for f in fs]
    for f in fs:
        code+=f"theorem eq_{f} : {ns}.{f} = Other.{f} := by rfl'\n"
    return code,['eq_'+f for f in fs]

def checks():
    for k in ('Mersenne','GCD','fold'):
        for case in ('baseline','fast'):
            code,names=bridge(k,case)
            yield k+'-'+case,code,names,True
    s,names=bridge('Mersenne','wrong')
    yield 'wrong-operation',s,[],False
    for mode in ('direct','cold'):
        yield 'sum-'+mode,example(mode,True),['addUp'],True
        yield 'wrong-sum-'+mode,example(mode,False),[],False
