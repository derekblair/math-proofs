#!/usr/bin/env python3
from random import Random
from functools import lru_cache
from itertools import combinations
from collections import Counter

N=128
def span(S):
    Q={0}
    for x in S: Q|={y^x for y in Q}
    return frozenset(Q)
@lru_cache(None)
def expand(seed,rank):
    if len(seed)>1<<rank:return frozenset()
    A={seed}
    while len(next(iter(A)))<(1<<rank):
        B=set()
        for U in A:
            for x in range(N):
                if x not in U:B.add(U|{x^y for y in U})
        A=B
    return frozenset(A)
def dot(x,y):return (x&y).bit_count()%2
def from_dual(seed,r):
    D=[x for x in range(1,N) if all(not dot(x,y) for y in seed)]
    K={S for X in combinations(D,7-r) if len(S:=span(X))==(1<<(7-r))}
    return {frozenset(x for x in range(N) if all(not dot(x,y) for y in Q)) for Q in K}
rng=Random(950345)
cases=0
for r in (4,5):
    for i in range(120):
        b=rng.sample(range(1,N),2+(i%6))
        S=span(b)
        P=expand(S,r);Q=from_dual(S,r)
        assert P==Q
        for U in P:
            x=rng.randrange(N)
            V={z^x for z in U}
            assert all((a^b) in U for a,b in combinations(V,2))
        cases+=1
assert len(expand(span((1,2)),4))==len(expand(span((1,2)),5))==155
print('primal span extension matches independent dual enumeration',cases)
print('rank4 and rank5 flats through one known plane',155,155)
