#!/usr/bin/env python3
"""Read the producer's literal arm witnesses as physical rooted trees."""
import ast
from functools import lru_cache
import sys
A,B,C=1,2,3
L=(0,B,A,C)
R=(0,C,A,B)
@lru_cache(None)
def prof(t):
    if isinstance(t,int):return frozenset({tuple(int(i==t) for i in range(6))})
    X,Y=map(prof,t)
    return frozenset(tuple(a[x]^b[y] for x,y in zip(u,v))
        for a,b in ((L,R),(R,L)) for u in X for v in Y)
def leaves(t):
    if isinstance(t,int):return [t]
    return leaves(t[0])+leaves(t[1])

def index(z):
    p=sum(1<<i for i,x in enumerate(z[:5]) if x&B)
    v=sum(1<<i for i,x in enumerate(z[:5]) if x&A)
    return p*32+v
n=0
for line in open(sys.argv[1]):
    row=line.split()
    s,k,m=map(int,row[:3])
    if s!=63:continue
    f=sum(int(x,16)<<(64*i) for i,x in enumerate(row[3:19]))
    t=ast.literal_eval(row[19])
    assert len(row)==20
    T=prof(t)
    assert len(T)==k and sum(1<<index(u) for u in T)==f
    while sorted(leaves(t))!=list(range(6)):
        assert isinstance(t,tuple)
        let=leaves(t[1]);assert 1<=len(let)<=2 and len(set(let))==len(let)
        t=t[0]
    n+=1
assert n==1013
print("1013 normalized orbits verified by their actual distinct-leaf seed and one-/two-mark suffix")
