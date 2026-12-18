"""Derive module names and public dependencies from the Lean 4.36.0 distribution only."""
from pathlib import Path
import re
import sys

def make(lib):
    sources = {'.'.join(p.relative_to(lib).with_suffix('').parts):p
               for p in (lib/'Init').rglob('*.lean')}
    for k,p in sorted(sources.items()):
        deps = re.findall(r'(?m)^public (?:meta )?import (?:all )?(Init\.[\w.]+)',p.read_text())
        yield ' '.join([k]+sorted(set(deps)))+'\n'

if __name__ == '__main__':
    print(''.join(make(Path(sys.argv[1])/'src/lean')),end='')
