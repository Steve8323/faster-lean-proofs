"""Find visible extern/export pairs with missing module initializers in Lean 4.36.

This source lint follows explicit imports and literal symbol names in Lean's
sources. It does not cover C/C++ runtime functions or computed attributes.
No files, binaries, timing data or proof state are created.
"""
from collections import defaultdict
from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parents[1]

def imports(text):
    # Do not treat imports in docstring examples as part of the module header.
    text=re.split(r'(?m)^(?:public |private |meta )*(?:namespace|section|open|def|inductive|structure|class|theorem|builtin_initialize|initialize|attribute|set_option|syntax)\b|^/-!',text,maxsplit=1)[0]
    text=re.sub(r'/\-.*?\-/','',text,flags=re.S)
    return set(re.findall(r'(?m)^[ \t]*(?:(?:public|meta|private) +)*import +(?:all +)?(Lean(?:\.\w+)*)\b',text))


def inspect(tree):
    links={}
    uses=defaultdict(set)
    exports=defaultdict(set)
    paths=[tree/'Lean.lean',*(tree/'Lean').rglob('*.lean')]
    if len(paths)<2:raise SystemExit('Pass the Lean installation prefix as argument')
    for p in paths:
        name='.'.join(p.relative_to(tree).with_suffix('').parts)
        text=p.read_text()
        links[name]=imports(text)
        for annotation in re.findall(r'@\[([^\]]*)\]',text):
            for symbol in re.findall(r'\bextern\s+"(\w+)"',annotation):
                uses[name].add(symbol)
            for symbol in re.findall(r'\bexport\s+(\w+)',annotation):
                exports[symbol].add(name)

    def unresolved(source):
        pending=list(imports(source))
        seen=set()
        while pending:
            m=pending.pop()
            if m in seen:continue
            seen.add(m)
            pending.extend(links.get(m,()))
        missing={s:sorted(exports[s]) for m in seen for s in uses[m]
                 if s in exports and exports[s].isdisjoint(seen)}
        return len(seen),missing

    for f in ['Retired.lean','Driver.lean']:
        n,missing=unresolved((here/f).read_text())
        print(f,n,'Lean modules,',len(missing),'unresolved Lean exports')
        for symbol,providers in sorted(missing.items()):
            print(' ',symbol,', '.join(providers))
        if f=='Retired.lean' and 'lean_grind_normalize' not in missing:
            raise SystemExit('Old launcher diagnostic did not reproduce')
        if f=='Driver.lean' and missing:
            raise SystemExit('Inspect the missing imports')


if __name__=='__main__':
    inspect(Path(sys.argv[1])/'src/lean')
