#!/usr/bin/env python3
"""Exact signed affine normal forms for eight spectral sites in rank 4 or 5."""
from itertools import combinations,permutations,product
import sys
r=int(sys.argv[1]);keep={int(x) for x in sys.argv[2:]}
assert r in (4,5) and keep
L=1<<r
basis=(0,*(1<<j for j in range(r)))
def chi(x,y):return 1-2*((x&y).bit_count()%2)
def row(extra):
    v=dict(extra);v.update((x,1) for x in basis)
    a=tuple((((-1)**r*sum(s*chi(x,y) for y,s in v.items()))+1)%3-1 for x in range(L))
    return (128//L)*sum(t!=0 for t in a)
def orbit(extra):
    signs=dict(extra)
    signs.update((x,1) for x in basis)
    S=tuple(signs)
    for B in permutations(S,r+1):
        t=B[0]
        v=[B[j+1]^t for j in range(r)]
        frm={0:0}
        for i,w in enumerate(v):
            if w in frm:break
            frm.update({u^w:a^(1<<i) for u,a in list(frm.items())})
        if len(frm)!=L:continue
        shift=sum((signs[B[j+1]]!=signs[t])<<j for j in range(r))
        yield tuple(sorted((frm[y^t],signs[y]*signs[t]*chi(shift,frm[y^t])) for y in S if y not in B))
pool={}
for E in combinations([x for x in range(L) if x not in basis],7-r):
    for sig in product((-1,1),repeat=len(E)):
        x=tuple(zip(E,sig))
        w=row(x)
        if w in keep:pool[x]=w
open_keys=set(pool)
counts={w:[sum(z==w for z in pool.values()),0] for w in keep}
while open_keys:
    key=min(open_keys)
    w=pool[key]
    O=set(orbit(key));assert min(O)==key and all(pool.get(x)==w for x in O)
    open_keys-=O;counts[w][1]+=1
    print(w,*[x for x,s in key],*[s for x,s in key])
print(counts,file=sys.stderr)
