#!/usr/bin/env python3
"""Independent exact role-orbit cover via 2x2x2 label occupancy."""
from itertools import product,combinations
from pathlib import Path
import re,sys
def make(k):
    return [sum(1<<i for i in ls) for ls in combinations(range(6),k)]
def canonical(a,b):
    return min(a,b,key=lambda m:(m.bit_count(),m))
def sig(l,r,t,x,y):
    T=[0]*8
    for i in range(6):T[(l>>i&1)+2*(r>>i&1)+4*(t>>i&1)]+=1
    return min(tuple(T[p^f^(2*g)] for p in range(8))
               for f,g in product(range(x+1),range(y+1)))
text=Path(sys.argv[1]).read_text()
n=0
for x,y in [(0,0),(0,1),(1,1)]:
    l=[3,7][x];R=make(2+y)
    allT={sig(l,r,t,x,y) for r,t in product(R,make(3))}
    pairs=re.findall(rf'^PAIR {x}{y} (\d+) (\d+) twig (\d+)',text,re.M)
    T=[sig(l,canonical(int(r),int(s)),int(t),x,y)for r,s,t in pairs]
    assert set(T)==allT and len(T)==len(allT)
    n+=len(T)
    print('role type',x,y,'exact occupancy orbits',len(T))
assert n==36
