"""Compare the two fixed-source trials. No timing result selects a proof."""
from pathlib import Path
from statistics import median
import contextlib
import io
import json
import check
import check_extra
import check_override


def read(folder):
    def load(name):
        return json.loads((folder/(name+'.json')).read_text())
    d=load('suite')
    job=load('modal')
    assert all(log[1]==0 for log in job['logs'] if isinstance(log,list))
    with contextlib.redirect_stdout(io.StringIO()):
        check.verify(d)
        check_extra.check_all(d,load('original'),load('examples'),load('transfer'))
        check_override.verify(load('control'))
    times={arm:[r for r in d['rows'] if r['arm']==arm] for arm in ['cold','direct']}
    return d,job,times


def metrics(row):
    return [row['ms'],*row['times'],row['ms']-sum(row['times'])]


def main():
    if not __debug__: raise SystemExit('Assertions are required.')
    here=check.base/'results/margin'
    installed,j1,a=read(here/'installed')
    image,j2,b=read(here)
    for k in ['sources','code','n','lean','audit']:
        assert installed[k]==image[k],k
    src={p.name:p.read_text() for p in check.inputs+[check.goals]+[
        check.here/n for n in check.rules+check.drivers+[
            'original.py','transfer.py','examples.py','mini_audit.py','control.py','mini.py']]}
    manifest=check.digest(json.dumps(src,ensure_ascii=False,indent=1)+'\n')
    assert manifest==j1['sha256']==j2['sha256']
    print('Both jobs match local source manifest',manifest)
    print('Generated code, toolchain version, types, dependencies and replay logs agree.')
    print('Every pair in collection order, optimized first in odd-numbered pairs.')
    print('| Pair | Installed direct, s | Installed optimized, s | Ratio | Image direct, s | Image optimized, s | Ratio |')
    print('|---|---:|---:|---:|---:|---:|---:|')
    allratios=[]
    for i in range(installed['n']):
        vals=[]
        for group in (a,b):
            u,v=group['direct'][i]['ms'],group['cold'][i]['ms']
            vals.append(f'{u/1000:.3f} | {v/1000:.3f} | {u/v:.4f}×')
            allratios.append(u/v)
        print('|',i+1,'|',' | '.join(vals),'|')
    print('Pairs over 3x:',sum(r>3 for r in allratios),'of',len(allratios))
    print('Median wall times and command times in milliseconds.')
    print('| Component | Installed direct | Installed optimized | Image direct | Image optimized |')
    print('|---|---:|---:|---:|---:|')
    for j,label in enumerate(['Total',*check.labels,'Other wall time']):
        m=[median(metrics(r)[j] for r in data[k]) for data in (a,b) for k in ('direct','cold')]
        print('|',label,'|',' | '.join(f'{v:.2f}' for v in m),'|')
    install=j1['logs'][0]['install_seconds']
    x,y=[a[k][0]['ms']/1000 for k in ('direct','cold')]
    print(f'If both first builds include a fresh Lean installation of {install:.3f}s, their ratio becomes {(install+x)/(install+y):.4f}x.')
    print('Each job starts with no project build outputs. Toolchain setup is outside build times.')


if __name__=='__main__':
    main()
