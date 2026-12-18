"""Dependency-directed imports and notation lowering for closed Lean proof modules."""
import os
from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / 'Margin'))
import bundle


class RuleFiles:
    # Keep the archived generator and its original proof libraries reproducible.
    def __truediv__(self, filename):
        if filename in ('Law.txt','ColdBytes.lean'):
            return here / filename
        return here.parent / 'Margin' / filename





def drop_unused(src):
    """Remove unreferenced shape declarations and isolated executable pairs.

    In the supported dialect these are top-level, not mutually recursive,
    and the two executable definitions share a namespace. Keep a declaration
    if any of its names occur elsewhere, including in constructors or tactics.
    """
    group = re.compile(
        r'(?m)^(?:'
        r'(?:structure|inductive) (\w+) where\n(?:[ \t]+[^\n]*\n)+'
        r'|def (\w+) [^\n]*:= [^\n]+\n\s*@\[implemented_by \2\]\n'
        r'def (\w+) [^\n]*:= [^\n]+\n)')
    def prune(m):
        other = src[:m.start()] + src[m.end():]
        symbols = [x for x in m.groups() if x]
        symbols.extend(re.findall(r'(?m)^ +(?:\| )?(\w+)', m[0]))
        if any(re.search(r'\b'+re.escape(x)+r'\b', other) for x in symbols):
            return m[0]
        return ''
    src = group.sub(prune, src)
    src = re.sub(r'(?m)^namespace (\S+)\n\s*end \1\n', '', src)
    return re.sub(r'(?m)^[ \t]*\n', '', src)


def explicit(src):
    """Lower infix notation on atomic scalar arguments. Leave other forms alone."""
    atom = r'(?:[A-Za-z_]\w*|[0-9]+)'
    binary = r'\(('+atom+r') ([+*]) ('+atom+r')\)'
    comp = re.compile(r'(?m)(:= )('+binary+'|'+atom+r') == ('+atom+r')$')
    def lower(m):
        arg = m[2]
        if m[3]:
            op = {'+':'HAdd.hAdd','*':'HMul.hMul'}[m[4]]
            arg = f'({op} {m[3]} {m[5]})'
        return m[1]+'BEq.beq '+arg+' '+m[6]
    src = comp.sub(lower, src)
    src = re.sub(r'(?m)^(theorem \w+ : )([\w.]+(?: \w+)*) = (true|false) := ',
                 r'\1Eq (\2) \3 := ', src)
    return src


def prepare(src):
    body = drop_unused(src.removeprefix(bundle.header)).replace('#time theorem ', 'theorem ')
    # Restrict the notation-free frontend to single-line scalar definitions
    # and simple theorem applications. All elaboration stays in stock Lean.
    lowered = explicit(body) if '== ' in body and 'def ' in body else body
    scalar = all(re.fullmatch(r'(?:namespace |end |set_option |open |def |@\[implemented_by |theorem ).+', line)
                 for line in lowered.splitlines())
    if scalar and 'theorem ' in body and not re.search(r'[^\w.:@=()\[\] \n_]|(?<!:)=',lowered.replace('by decide +kernel','')):
        lib = 'Tactics' if 'by decide +kernel' in body else 'Prelude'
        return 'module\nprelude\npublic import Init.'+lib+'\npublic section\n'+lowered
    if re.search(r'\b(?:UInt\d+|ByteArray|Array|String|Char|Float)\b',body):
        header = bundle.header
        if 'BitVec ' not in body and 'termination_by' not in body:
            header = re.sub(r'(?m)^public import Init\.(?:Data\.BitVec\.(?:Bitblast|Package)|WFTactics|WFComputable|Omega|Ext)\n', '', header)
        return header+body
    libs = ['Tactics']
    if re.search(r'\b(?:List|BitVec)\b|\[\]', body):
        libs.extend(['Data.List.Basic','Data.Nat.Basic'])
    if 'termination_by' in body:
        libs.extend(['WFTactics','Data.Nat.Basic'])
    if 'BitVec' in body:
        libs.extend(['Data.BitVec.Bootstrap','Data.BitVec.Bitblast','Data.BitVec.Package','Data.BitVec.Lemmas',
                     'Data.Range.Lemmas','Data.List.Monadic','SimpLemmas','Simproc','Ext'])
    header = 'module\nprelude\n' + ''.join('public import Init.'+n+'\n' for n in dict.fromkeys(libs))
    if 'for ' in body:
        header += 'import all Init.Data.Range.Basic\n'
    return header+'public section\n'+body


def emit(sources, query, arm):
    if arm not in ('direct', 'cold', 'matched'):
        raise ValueError(arm)
    root = bundle.root
    try:
        bundle.root = RuleFiles()
        text = prepare(bundle.generate(sources, query, 'cold' if arm == 'matched' else arm))
    finally:
        bundle.root = root
    if arm == 'matched':
        return text.replace('public import Init.Prelude\n', 'public import Init.Tactics\n', 1)
    return text


if __name__ == '__main__':
    mode, goal, *files = sys.argv[1:]
    if os.listdir('.'):
        raise FileExistsError('Use a new build directory')
    text = emit([Path(p).read_text() for p in files], Path(goal).read_text(), mode)
    Path('Proof.lean').write_text(text)
    os.execvp('lean',['lean','-M4800','-j1','-DElab.async=false','-Dlinter.all=false','-o','Proof.olean','Proof.lean'])
