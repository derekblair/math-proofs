#!/usr/bin/env python3
"""Exhaustive root-cycle example; closure bound is a written proof."""
from itertools import product
from fractions import Fraction as Q
from random import Random

def close(V,mass,edge,refs):
    refmass = [sum(mass[v] for v in A) for A in refs]
    assert all(refmass)
    labels={}
    for x in V:
        M=[2*sum(mass[v] for v in A if edge(x,v)) > r for A,r in zip(refs,refmass)]
        J=[j for j in range(5) if M[(j-1)%5] and M[(j+1)%5]]
        if J: labels[x]=J[0]
    assert all(not edge(x,y) or (labels[x]-labels[y])%5 in (1,4) for x in labels for y in labels)
    return labels

V=tuple(product(range(5),range(5)))
mass={v:1 for v in V}
def edge(u,v):
    return (u[0]-v[0])%5 in (1,4) and u[1]!=v[1]
def rooted(r):
    return [{v for v in V if edge(v,r[(j-1)%5]) and edge(v,r[(j+1)%5])} for j in range(5)]

rs=0; best=0; worst=25
for ids in product(range(5),repeat=5):
    r=tuple(enumerate(ids))
    if not all(edge(r[j],r[(j+1)%5]) for j in range(5)): continue
    T=rooted(r); k=sum(map(len,T))
    L=close(V,mass,edge,T)
    assert len(L)==len(V)
    assert all(L[v]==v[0] for v in V)
    best=max(best,k); worst=min(worst,k); rs+=1
assert (rs,worst,best)==(1020,15,17),(rs,worst,best)
print(f'{rs} rooted cycles: original core mass {worst}/25 to {best}/25; closure 25/25 for every root.')

rng=Random(1282202)
tests=0
for _ in range(400):
    U=tuple(range(12))
    # Random triangle-free specialization (not limited to a C5 blowup).
    E=set()
    cand=[(i,j) for i in U for j in range(i)]
    rng.shuffle(cand)
    for i,j in cand:
        if rng.randrange(3) or any((max(i,k),min(i,k)) in E and (max(j,k),min(j,k)) in E for k in U):continue
        E.add((i,j))
    weight={i:rng.randint(1,20) for i in U}
    for _ in range(8):
        A=[{u for u in U if rng.randrange(3)==0} for j in range(5)]
        if any(not B for B in A): continue
        close(U,weight,lambda i,j:(max(i,j),min(i,j)) in E,A)
        tests+=1
print(f'{tests} independent exact weighted no-forbidden-edge checks, including overlapping reference sets.')
