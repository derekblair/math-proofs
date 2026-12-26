#!/usr/bin/env python3
"""Direct controls for the rank-preserving cut and exact basis pruning."""
from itertools import combinations
from random import Random
from collections import Counter

A=[0,1,2,4,8,16,32,64,57,86,115,124]
H={d for d in range(1,128) if min(c:=sum((x&d).bit_count()%2 for x in A),12-c)==3}
assert len(H)==16
J=[1,2,4,8,21,33,66]
def span(S):
    z={0}
    for x in S:z|={y^x for y in z}
    return z
assert set(J)<=H and len(span(J))==128
for n in range(1,128):
    assert any((n&d).bit_count()%2 for d in H)
assert all(min(a+b,a+19-b,31-a-b,31-a-19+b)<=12
           for a in (3,9) for b in range(20))
print('full rank',len(H),'three-cuts;',127,'nonzero normals;',40,'two-lift controls')

def pivot_possible(P,inP,avail,need,z):
    S=span([P[i] for i in inP])
    if len(S)!=2**len(inP):return False
    keep=[i for i in avail if P[i] not in S]
    missing=5-len(inP)
    return (0<=missing<=min(need,len(keep)) and 0<=need-missing<=z and
            len(span(S|{P[i] for i in keep}))==32)
def ref(P,inP,avail,need,z):
    for t in range(max(0,need-z),min(need,len(avail))+1):
        for I in combinations(avail,t):
            sel=list(inP)+list(I)
            if len(sel)==5 and len(span(P[i] for i in sel))==32:return True
    return False
rng=Random(76122039);cnt=Counter()
for i in range(2400):
    N=rng.randrange(4,14)
    P=[rng.randrange(1<<(3+i%3)) for _ in range(N)]
    U=rng.sample(range(N),rng.randrange(N+1))
    inP=U[:rng.randrange(len(U)+1)]
    avail=U[len(inP):]
    need=rng.randrange(10);z=rng.randrange(9)
    ok=ref(P,inP,avail,need,z)
    assert pivot_possible(P,inP,avail,need,z)==ok
    cnt[ok]+=1
print('exhaustive subset/quota controls',sum(cnt.values()),sorted(cnt.items()))
