#!/usr/bin/env python3
# Independently validate each counterwindow of the extension rule by literal NAE.
from itertools import product
from pathlib import Path
G={'P3':(3,((0,1),(1,2))), 'EI':(3,((0,1),)), 'EE':(4,((0,1),(2,3))), 'P4':(4,((0,1),(1,2),(2,3)))}
def lits(row):
    return list(map(int,row.rstrip(',').split(',')))
def wing_cases(Gk, masks, colors, perm):
    n,E=G[Gk]
    idx=len(E)
    A=[[] for _ in range(6)]
    for j,S in enumerate(masks):
        for x in range(n):
            if S>>x&1:
                A[perm[j]].append((x,colors>>idx&1)); idx+=1
    for W in product(range(2),repeat=n):
        if any(W[u]==W[v]==(colors>>k&1) for k,(u,v) in enumerate(E)):
            continue
        yield [[c for c in range(2) if all(W[x]!=d or c!=d for x,d in st)] for st in A]
bad=0
for line in Path('MULTI.log').read_text().splitlines():
    if not line.startswith('witness '):continue
    _,l,r,L,e,R,f,p=line.split()
    for A,B in product(wing_cases(l,lits(L),int(e),range(6)),wing_cases(r,lits(R),int(f),lits(p))):
        for t in range(2):
            assert not all(any(a!=t or b!=t for a,b in product(Aj,Bj)) for Aj,Bj in zip(A,B))
    bad+=1
assert bad==3
print("literal NAE counterwindows independently validated:",bad)
