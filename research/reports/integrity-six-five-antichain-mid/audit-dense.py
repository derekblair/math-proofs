"""Independent extension counts for one maximum-order literal poset."""
from functools import cache
from pathlib import Path
import subprocess
import sys

def indices(m):
    while m:
        b=m&-m; m^=b
        yield b.bit_length()-1

def ideal_count(pred):
    @cache
    def f(remaining):
        if not remaining:
            return 1
        return sum(f(remaining ^ (1<<i)) for i in indices(remaining)
                   if not (pred[i]&remaining))
    out=f((1<<len(pred))-1)
    visited=f.cache_info().currsize
    f.cache_clear()
    return out,visited

def audit(t,s,exe):
    A=list(indices(t)); B=list(indices(s))
    n=5+len(A)+len(B)
    pred=[0]*n
    for j,a in enumerate(A,5):
        pred[j]=a
    for j,b in enumerate(B,5+len(A)):
        for x in indices(b):
            pred[x]|=1<<j
    total,r1=ideal_count(pred)
    pred[1]|=1
    before,r2=ideal_count(pred)
    p=subprocess.run([exe,'--rows'],input=f'{t} {s}\n',text=True,capture_output=True,check=True)
    a,b,e,u=map(int,p.stdout.split())
    assert (a,b,e,u)==(t,s,total,before)
    print(f'n={n} masks=({t},{s}) extensions={total} anchor01={before} ideals={r1}/{r2}')

if __name__=='__main__':
    path=Path(sys.argv[1]);exe=sys.argv[2]
    n,k=map(int,sys.argv[3:5])
    with path.open() as f:
        t,s=next((t,s) for t,s in (tuple(map(int,l.split())) for l in f)
                 if t.bit_count()==k and 5+t.bit_count()+s.bit_count()==n)
    audit(t,s,exe)
