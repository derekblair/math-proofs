from fractions import Fraction as F
from itertools import combinations
from random import Random
from collections import Counter

def parts(t):
    if not t: yield ()
    else:
        x,*r=t
        for p in parts(r):
            yield ((x,),)+p
            for i,b in enumerate(p):yield p[:i]+((x,)+b,)+p[i+1:]

a=F(44018350940988,10**14); b=1-a
ps=list(parts(range(5)))
assert len(ps)==len(set(ps))==52
for p in ps:
    per={1:a-b,2:3*a/2-2*b}
    e=sum(per.get(len(B),-b) for B in p)
    assert e <= -b
assert b<3*a/2 and b>a
print('52 exact-rational witness-partition inequalities PASS')

r=Random(34071)
check=0
for _ in range(1000):
    h=r.randrange(6,11); N=r.randrange(8,20); B=r.randrange(2,5)
    A=[set(r.choices(range(h),k=B)) for x in range(N)]
    HH=[{z for z in range(h) if r.random()<.5} for u in range(h)]
    D=[{z for z in range(h) if r.random()<.5} for y in range(N)]
    L=[set(r.choices(range(N),k=B)) for x in range(N)]
    S=[set.union(*(D[y] for y in l)) for l in L]
    M=[(x,z) for x in range(N) for z in S[x] if r.random()<.35]
    hit=Counter((u,z) for x in range(N) for u in A[x] for z in HH[u]&S[x])
    cut=Counter((u,z) for x,z in M for u in A[x] if z in HH[u])
    remain=Counter((u,z) for x in range(N) for u in A[x] for z in HH[u]&S[x]
                   if (x,z) not in M)
    assert remain+cut==hit
    assert sum(cut.values())==sum(sum(z in HH[u] for u in A[x]) for x,z in M)
    for Q in combinations(range(h),5):
        ys={q:{y for y in range(N) if q in D[y]} for q in Q}
        for x in range(N):
            if set(Q)<=S[x]:
                witness=[next(y for y in L[x] if y in ys[q]) for q in Q]
                assert all(y in ys[q] for y,q in zip(witness,Q))
                check+=1
print('1000 literal triplet deletion controls and',check,'five-column witnesses PASS')
