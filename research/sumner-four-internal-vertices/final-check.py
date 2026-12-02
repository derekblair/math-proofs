#!/usr/bin/env python3
from pathlib import Path
from itertools import product
def load(p):
    M={}
    O=set()
    for row in Path(p).read_text().splitlines():
        kind,*vals=row.split()
        v=tuple(map(int,vals))
        if kind=='TOTAL':M[v[:2]]=v[2:]
        else:
            assert kind=='OPEN'
            if v[0]==1:O.add(v)
    return M,O
M,_=load('PATH-LOG.txt');star,O=load('STAR-LOG.txt')
assert {k for k in M if k[0]==0}=={(0,f) for f in range(8)}
assert set(star)=={(1,f) for f in range(8)}
for f in range(8):
    assert M[0,f]==(57537 if f in (0,7) else 57600,57600)
    assert star[1,f]==(54000 if f in (0,7) else 53991,54000)
def code(x):return sum(t*4**i for i,t in enumerate(x))
expect=set()
for a in (1,2,3):
    b,c=[i for i in (1,2,3) if i!=a]
    for y,z in product(range(1,4),repeat=2):
        L=[0]*4;R=[0]*4
        L[a]=3;R[b]=y;R[c]=z
        f=1<<(a-1)
        i,j=code(L),code(R)
        expect.add((1,f,i,j))
        expect.add((1,7^f,j,i))
assert len(expect)==54 and expect==O
print('path nonmonotone: 345600/345600; path monotone: Reid–Wormald')
print('star windows: 431946/432000; exact 54 cases one signed shape family up to reversal and arm relabeling')
