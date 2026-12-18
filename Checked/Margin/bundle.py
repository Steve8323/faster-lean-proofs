"""Build standalone proof batches from trusted, self-contained Lean definitions."""
from pathlib import Path
import os,sys,re
root=Path(__file__).resolve().parent
name=r"[A-Za-z_][A-Za-z_0-9'!?]*(?:\.[A-Za-z_][A-Za-z_0-9'!?]*)*"

def strip_comments(s):
    """Flat comments and ordinary string literals in the standalone input dialect."""
    def replace(m):
        t=m[0]
        if t.startswith('"'): return t
        if '/-' in t[2:]: raise ValueError('nested block comments not supported')
        return re.sub(r'[^\n]', ' ', t)
    return re.sub(r'"(?:[^"\\]|\\.)*"|(?s:/-.*?-/)|--[^\n]*',replace,s)


# One import set for proof-only batches on either arm. Full-source controls use Init.
header="""module
prelude
public import Init.Data.String.Basic
public import Init.Data.Range.Lemmas
public import Init.Data.UInt.Bitwise
public import Init.Data.BitVec.Bitblast
public import Init.Data.BitVec.Package
public import Init.WFTactics
public import Init.WFComputable
public import Init.SimpLemmas
public import Init.Simproc
public import Init.Data.List.Nat.Range
public import Init.ByCases
public import Init.Omega
public import Init.NotationExtra
public import Init.Ext

public import Init.Data.BitVec.Bootstrap
public import Init.Data.Array.Bootstrap
public import Init.Data.List.Monadic
public import Init.Data.List.Range
public import Init.Data.Array.Lemmas
public import Init.Data.String.Lemmas.Basic
public import Init.Data.ByteArray.Lemmas
public import Init.Data.UInt.Lemmas
public import Init.Data.BitVec.Lemmas
public import Init.Data.Nat.Mod
import all Init.Data.Range.Basic
public section
"""

def state_widths(body):
    """Discover tuple candidates from assignments at the same loop nesting level."""
    for loop in re.finditer(r'^( *)for .+ do *$', body, re.M):
        updates=set()
        for line in body[loop.end():].splitlines():
            if not line.strip(): continue
            indent=len(line)-len(line.lstrip())
            if indent<=len(loop[1]): break
            if indent==len(loop[1])+2:
                updates.update(re.findall(r'(?:^|;) *(\w+) *:=',line))
        if len(updates)>1:
            yield len(updates)

def tuple_rule(n):
    """Conjugate a fold by the retraction UInt32 -> Nat -> UInt32 for each field."""
    t=' × '.join(['UInt32']*n)
    u=t.replace('UInt32','Nat')
    def fields(fn):
        return '('+', '.join(fn+' (s'+'.2'*i+('.1' if i<n-1 else '')+')' for i in range(n))+')'
    return f"""namespace Checked.Tuple{n}
noncomputable def encode (s : {t}) : {u} := {fields('UInt32.toNat')}
noncomputable def decode (s : {u}) : {t} := {fields('UInt32.ofNat')}
theorem lower {{β : Type}} (xs : List β) (f : ({t}) → β → ({t})) (z : {t}) :
    xs.foldl f z = decode (xs.foldl (fun s i => encode (f (decode s) i)) (encode z)) := by
  have hinv (x : {t}) : decode (encode x) = x := by simp only [encode, decode, UInt32.ofNat_toNat]
  exact (hinv _).symm.trans (congrArg decode (List.foldl_hom encode (fun x y => by simp only [hinv])).symm)
end Checked.Tuple{n}
"""

def tuple_steps(seen,libs,script):
    widths=sorted(set(state_widths('\n'.join(seen.values()))))
    if not widths: return script
    rules=[]
    for n in widths:
        ns='Checked.Tuple'+str(n)
        if ns not in libs: libs[ns]=tuple_rule(n)
        rules.extend(ns+'.'+x for x in ['lower','encode','decode'])
    rules.extend(n for n,b in seen.items() if 'private def ' in b and ': UInt32 :=' in b and ('<<<' in b or '>>>' in b))
    rules.extend("""Prod.fst Prod.snd UInt32.toNat_xor UInt32.toNat_or UInt32.toNat_and
       UInt32.toNat_not UInt32.toNat_shiftRight UInt32.toNat_shiftLeft UInt32.toNat_add
       UInt32.toNat_ofNat' UInt32.toNat_ofNat Nat.mod_mod Nat.reducePow Nat.reduceMod""".split())
    return script.replace('get, atIdx]', 'get, atIdx, '+', '.join(rules)+']')

def format_steps(raw, seen, ds, first_line, libs, script):
    """Compare literal strings and concatenated character loops on their character lists."""
    formatters=[n for n,b in seen.items() if re.search(r': String *:=',b)]
    if not any('Array Char' in seen[n] and '.push ' in seen[n] for n in formatters): return script
    joins=[n for n in formatters if '++' in seen[n]]
    if len(joins)!=1: return script
    op=joins[0]
    t=re.search(r'\(\w+ *: *('+name+r')\) *: String *:=',seen[op])
    if not t: return script
    typ=t[1] if '.' in t[1] or not ds[op][0] else ds[op][0]+'.'+t[1]
    lines=raw.splitlines(keepends=True)
    literals={}
    for n,b in seen.items():
        i=first_line[n]
        for lit in re.findall(r'==\s*"([A-Za-z0-9]+)"',''.join(lines[i:i+b.count('\n')])):
            literals.setdefault(lit,'literal'+str(len(literals)))
    if not literals: return script
    key='Checked.Format'+str(len(libs))
    ls=''
    for lit, ident in literals.items():
        chars='['+','.join(map(repr,lit))+']'
        ls+=f'theorem {ident} : "{lit}" = String.ofList {chars} := Eq.refl "{lit}"\n'
    libs[key]=f"""namespace {key}
theorem pushMap (xs : List Nat) (f : Nat → Char) (s : String) :
    xs.foldl (fun t i => t.push (f i)) s = s ++ String.ofList (xs.map f) := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, List.map_cons, String.ofList_cons, ← String.append_assoc, String.append_singleton]
theorem listEq (a b : List Char) : (String.ofList a == String.ofList b) = (a == b) := by
  exact Bool.eq_iff_iff.mpr (beq_iff_eq.trans (String.ofList_inj.trans beq_iff_eq.symm))
theorem charList (a : Array Char) (i : Nat) : a[i]! = a.toList[i]! := by
  exact Array.getElem!_toList.symm

{ls}
noncomputable def formatted (x : {typ}) : {{l : List Char // {op} x = String.ofList l}} := by
  refine' ⟨_, _⟩
  rotate_left
  simp -implicitDefEqProofs -failIfUnchanged only [{', '.join(formatters)}, pushMap,
    String.empty_append, ← String.ofList_append, charList, loop, pure_bind, Id.run_pure, Nat.sub_zero]
  rfl
theorem fmt (x : {typ}) : {op} x = String.ofList (formatted x).val := (formatted x).property
noncomputable def fmtEq (x : {typ}) (l : List Char) : Bool := (formatted x).val == l
theorem fmtEqDef (x : {typ}) (l : List Char) : ({op} x == String.ofList l) = fmtEq x l := by
  rw [fmt, listEq]
  rfl
end {key}
"""
    rules=', '.join(key+'.'+r for r in ['fmtEqDef',*literals.values()])
    return script.replace('count_eq, wordList]', 'count_eq, wordList, '+rules+']')

def outer_count(body):
    """Follow straight-line local definitions feeding a nested range bound."""
    lines=body.splitlines()
    for i,line in enumerate(lines):
        loop=re.fullmatch(r'  for \w+ in \[:(\w+)\] do *',line)
        if not loop: continue
        nested=[]
        for l in lines[i+1:]:
            if not l.strip(): continue
            if not l.startswith('    '): break
            nested.append(l)
        if not any('.set!' in l for l in nested): continue
        bound=loop[1]
        needed={bound}
        context=[]
        for l in reversed(lines[:i]):
            m=re.fullmatch(r'  let (\w+)(?: *: *Nat)? *:= *(.+)',l)
            if m and m[1] in needed:
                context.append(l.strip())
                needed.remove(m[1])
                needed.update(re.findall(r'\w+',m[2]))
        if context:
            return '; '.join(context[::-1]+[bound])

def share_transform(seen,ds,libs,script,hints):
    """Specialize one loop once, with its length proved separately at each use."""
    for fn,body in seen.items():
        if not ('.set!' in body and 'ByteArray' in body): continue
        t=re.search(r'\((\w+) *: *ByteArray\) *: *('+name+r') *:=',body)
        if not t: continue
        count=outer_count(body)
        if not count: continue
        arg=t[1]
        typ=t[2] if '.' in t[2] or not ds[fn][0] or t[2] in ('Nat','UInt32','Bool','UInt64') else ds[fn][0]+'.'+t[2]
        ns='Checked.Translate'+str(len(libs))
        guard=f'({arg} : ByteArray) (h : ({count}) = 1)'
        prefix='count_eq, wordList'
        fmt=re.search(r'count_eq, wordList, (Checked\.Format[^\]]+)',script)
        small=script.replace(hints+', loop',fn+', loop').replace('disch := decide +kernel','disch := assumption')
        if fmt: small=small.replace(prefix+', '+fmt[1],prefix)
        small=small.replace('    decide +kernel','    rfl')
        libs[ns]=f"""namespace {ns}
noncomputable def lowered {guard} : {{ t : {typ} // {fn} {arg} = t }} := by
    refine' ⟨_, _⟩
    rotate_left
    {small}
theorem translated {guard} : {fn} {arg} = (lowered {arg} h).val := (lowered {arg} h).property
end {ns}
"""
        items=[n if n!=fn else ns+'.translated' for n in hints.split(', ')]
        if fmt: items.append(fmt[1])
        return ('simp -implicitDefEqProofs (disch := decide +kernel) only ['+
                ', '.join(items)+']\n    decide +kernel')
    return script

def generate(sources,proofs,arm='cold'):
    direct=arm=='direct'
    raw='\n'.join(sources)+'\n'
    queries=re.sub(r'^import '+name+r' *\n','',proofs,flags=re.M)
    if arm=='stock': return raw+queries
    raw=strip_comments(raw)
    text=re.sub(r'"(?:[^"\\]|\\.)*"',' ',raw)
    implementations=set(re.findall(r'implemented_by +('+name+r')',text))
    overrides=set(re.findall(r'@\[implemented_by [^\]]+\]\s*def +('+name+r')',text))
    first_line={}
    if re.search(r'\b(axiom|sorry|admit|native_decide)\b',text): raise ValueError('unsupported source')
    ds={}
    scope=[]
    blocks=list(re.finditer(r'^(private +)?(def|namespace|end|inductive|structure) +('+name+r')',text,re.M))
    for i,m in enumerate(blocks):
        private,kind,n=m.groups()
        if kind=='namespace': scope.append(n); continue
        if kind=='end':
            if scope.pop()!=n: raise ValueError('namespace')
            continue
        if kind!='def': continue
        stop=blocks[i+1].start() if i+1<len(blocks) else len(text)
        key='.'.join(scope+[n])
        if key in ds: raise ValueError('duplicate '+key)
        first_line[key]=text.count('\n',0,m.start())
        ds[key]=('.'.join(scope),text[m.start():stop],not private)
    libs={}
    steps={}
    used=set()
    complete=True
    hits=0
    def select(m):
        nonlocal complete,hits
        hits+=1
        start,head,tail=m.groups()
        scopes=re.findall(r'^open ('+name+r')$',queries[:m.start()],re.M)
        roots=sorted({k for k in [head]+[ns+'.'+head for ns in scopes] if k in ds})
        if len(roots)!=1:
            complete=False
            return m[0]
        todo=roots[:]
        seen={}
        for n in todo:
            if n in seen: continue
            ns,b,public=ds[n]
            seen[n]=b
            for tok in re.finditer(name,b):
                word=tok[0]
                for ref in (word,ns+'.'+word):
                    if ref in ds: todo.append(ref)
                if '.' in word or (tok.start() and b[tok.start()-1]=='.'):
                    methods=[x for x in ds if x.startswith(ns+'.') and x.endswith('.'+word.split('.')[-1])]
                    if len(methods)==1: todo.append(methods[0])
        used.update(seen)
        if direct: return m[0]
        body='\n'.join(seen.values())
        expr=start+head+tail
        if '.set!' in body and 'Array' in body: lib,tac='ColdBytes','cold_bytes'
        elif 'UInt32' in body and 'for ' in body: lib,tac='ColdWords','cold_words'
        elif 'BitVec' in body and '<<<' in body and '&&&' in body: lib,tac='Circuit','reduce_circuit'
        elif '.all ' in body and 'let rec ' in body:
            from string import Template
            for fn,b in seen.items():
                maker=re.search(r'let rec (\w+) : Nat → Nat → (\w+) → List Nat →',b)
                test=re.search(r'\.all +\(\w+\.(\w+) +·\)',b)
                add=re.search(r'\(\w+\.(\w+) [^()]+\) \(\S+ ::',b)
                if not (maker and add and test): continue
                ns=ds[fn][0]
                tree=ns+'.'+maker[2]
                lookup=tree+'.'+test[1]
                insert=tree+'.'+add[1]
                if lookup not in seen or insert not in seen: continue
                ctors=re.search(r'inductive '+maker[2]+r' where\s*\| (\w+)\s*\| (\w+) ',text)
                if not ctors: continue
                builder=fn+'.'+maker[1]
                law='Checked.Member.'+builder+'.allInserted'
                # Recognize a full traversal, membership, and out-of-range lookup.
                order=re.search(r'let +(\w+) *:= *\w+\.(\w+) *\[\]',b)
                sorted_by=order and re.search(r'\b(\w+) +'+re.escape(order[1])+r'\s*&&',b)
                init=re.search(r'\b'+re.escape(maker[1])+r' +\w+ +(\d[\d_]*) +\.'+re.escape(ctors[1])+r' *\[\]',b)
                probe=re.search(r'!\s*\(\w+\.'+re.escape(test[1])+r' +(\d[\d_]*)\)',b)
                modulus=re.search(r'%\s*(\d[\d_]*)\s*\n',b)
                if (sorted_by and init and probe and modulus and 0 < int(modulus[1]) <= int(probe[1])
                        and tree+'.'+order[2] in seen and ns+'.'+sorted_by[1] in seen
                        and re.search(r' = true$',tail)):
                    libs[law]=Template((root/'Law.txt').read_text()).substitute(
                        space=law.rsplit('.',1)[0],builder=builder,tree=tree,leaf=ctors[1],node=ctors[2],
                        insert=insert,lookup=lookup,order=tree+'.'+order[2],sorted=ns+'.'+sorted_by[1],
                        limit=modulus[1],check=fn,seed=init[1],missing=probe[1])
                    return expr+' := '+law+' _'
                law+='Only'
                libs[law]=Template((root/'Member.txt').read_text()).substitute(law=law,builder=builder,tree=tree,leaf=ctors[1],node=ctors[2],insert=insert,lookup=lookup)
                eqs=', '.join(n+'.eq_def' for n in seen if n==fn or n==roots[0])
                return (expr+' := by\n  simp -implicitDefEqProofs only ['+eqs+']\n  rw [← Prod.eta ('+builder+' _ _ _ [])]\n  dsimp only\n  simp -implicitDefEqProofs only ['+law+', Bool.and_true, Bool.true_and]\n  decide +kernel')
            return m[0]
        elif 'termination_by' in body and '%' in body and re.fullmatch(r'[ ()0-9^+*/%=-]+',tail):
            return start+head+re.sub('[0-9]+',r'(\g<0> : Nat)',tail)+' := by decide +kernel'
        elif len(seen)==1 and '==' in body and re.search(' = (true|false)$',tail):
            return expr+' := Eq.refl '+tail.split()[-1]
        else: return m[0]
        if lib not in libs:
            src=(root/(lib+'.lean')).read_text()
            prefix,script=src.split('macro "'+tac+'"',1)
            libs[lib]=re.sub(r'open (\S+) in\s*$',r'open \1\n',prefix)
            steps[lib]=script.split(chr(96)+'(tactic| (',1)[1].strip()[:-2].rstrip()
        hints=', '.join(n for n in seen if ds[n][2] and not (lib=='ColdBytes' and re.search(r': String *:=',seen[n]) and 'Array' not in seen[n]))
        script=steps[lib].replace('$[$hs:ident],*',hints)
        if lib=='ColdBytes':
            script=tuple_steps(seen,libs,script)
            script=format_steps(raw,seen,ds,first_line,libs,script)
            script=share_transform(seen,ds,libs,script,hints)
        return expr+' := by\n    '+script
    out=re.sub(r'^((?:#time )?theorem '+name+r' *: *)('+name+r')([^\n]*) := by decide \+kernel$',select,queries,flags=re.M)
    if complete and used and len(re.findall(r'^(?:#time )?theorem ',queries,re.M))==hits:
        lines=raw.splitlines(keepends=True)
        for n,(ns,b,public) in ds.items():
            if n in used or '@[' in b or n.split('.')[-1] in implementations: continue
            i=first_line[n]
            if i>0 and '@[' in lines[i-1]: continue
            for j in range(i,i+b.count('\n')): lines[j]=''
        raw=''.join(lines)
    # Skip default instance generation for plain word records used only as
    # containers. The accepted source dialect requires projections for these
    # records. Any remaining instance use must still elaborate in Lean.
    if not re.search(r'\b(?:repr\w*|instRepr\w*|instBEq\w*|default|inferInstance)\b',raw+queries):
        raw=re.sub(r'(?m)^(structure \w+ where\n(?: +\w+ *: *UInt(?:8|16|32|64) *\n)+) +deriving (?:Repr|DecidableEq|BEq|Inhabited)(?:, *(?:Repr|DecidableEq|BEq|Inhabited))* *$',r'\1',raw)
    code=header+raw+'\n'.join(libs.values())+'\n'+out
    def proofdef(m):
        if m[2] in implementations or m[2] in overrides: return m[0]
        # Make local recursive auxiliaries visible to the generated proof.
        expose='@[expose] ' if not m[1] and re.match(r'[^\n]*\n +let rec ', code[m.end():]) else ''
        return expose+(m[1] or '')+'noncomputable def '+m[2]
    return re.sub(r'^(private )?def +('+name+r')',proofdef,code,flags=re.M)

if __name__=='__main__':
    arm,variant,proof,*defs=sys.argv[1:]
    if arm not in ['direct','cold','stock'] or variant!='standard': raise ValueError('unsupported mode')
    s=generate([Path(f).read_text() for f in defs],Path(proof).read_text(),arm)
    if Path('Proof.olean').exists() or Path('Proof.lean').exists(): raise FileExistsError('use an empty output directory')
    Path('Proof.lean').write_text(s)
    os.execvp('lean',['lean','-M4800','-j1','-DElab.async=false','-Dlinter.all=false','-o','Proof.olean','Proof.lean'])
