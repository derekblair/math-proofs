#!/usr/bin/env python3
"""Exact sanity replays for high M arithmetic, common-cut private cohorts and suffix envelopes."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
from math import factorial
from random import Random

assert 4*F(43,441)<F(5,8)**2
assert 1+F(43,441)<F(11,10)
assert F(13,21)*8192+F(5,21)+F(11,5)<F(2,3)*8192
slope=F(5,39)+F(5,63)
constant=F(5,13)+F(10,21)+F(8,13)*F(11,5)-2
assert slope==F(170,819)<F(5,24) and slope*8192+constant<F(5,24)*8192
assert 44**2+4*44==2112 and 8192-2*2112>61**2+4*61
assert F(1,61)+F(1,35)<F(1,22)
assert 35**2+4*35==1365 and 8192-2*1365>71**2+4*71
assert F(1,71)+F(1,32)<F(1,22)
assert 32**2+4*32==1152 and 8192-2*1152>F(8192,3)
assert F(141,4900)<F(1,32) and 4*32**2*F(1,32)<12**2
assert F(1,9)+F(780,8192)<F(5,24)
assert F(1,3)*(F(1,5)+F(1,3))==F(8,45)<F(5,24)
assert F(1,5)**2+F(1,3)**2==F(34,225)<F(1,6)

def count(pred):
    N=len(pred); all_bits=(1<<N)-1
    @lru_cache(None)
    def go(mask):
        if mask==all_bits:return 1
        return sum(go(mask|1<<j) for j,p in enumerate(pred)
                   if not(mask>>j&1) and not(p&~mask))
    return go(0)

def fixture(r,lo,hi,cap=0,base=0):
    # Cohorts are modeled internally by chains. Any other internal shape
    # multiplies every constrained count by the same internal-extension factors.
    q=[0]*3
    def below(i,j):q[j]|=1<<i
    def chain(k):
        A=list(range(len(q),len(q)+k))
        q.extend([0]*k)
        for a,b in zip(A,A[1:]): below(a,b)
        return A
    groups=[chain(x-1) for x in r]
    L=chain(lo); U=chain(hi); B=chain(cap); V=chain(base)
    for j in range(3):
        if groups[j]:
            below(groups[j][-1],j)
            if B:below(groups[j][-1],B[0])
            if V:below(V[-1],groups[j][0])
        if V:below(V[-1],j)
        if L:below(L[-1],j)
        if U:below(j,U[0])
    # Whole-poset transitivity enforces all inherited edges.
    Z=count(q)
    def add(edges):
        f=q[:]
        for i,j in edges:f[j]|=1<<i
        return count(f)
    FWD={}
    for i,j in [(0,1),(0,2),(1,2)]:
        FWD[i,j]=add([(i,j)])
        if r[i]<=r[j]:
            assert 2*FWD[i,j]>=Z and (r[i]+r[j])*FWD[i,j]<=r[j]*Z
        else:
            assert 2*FWD[i,j]<=Z and (r[i]+r[j])*FWD[i,j]>=r[j]*Z
    for i in (0,1):
        pin=Z-add([(d,2) for d in groups[i]])
        # r_i=1 means the cohort is empty; both sides are zero.
        assert (r[i]+r[2]-1)*pin<=(Z-FWD[i,2])*(r[i]-1)
    P=Z-add([(d,2) for G in groups[:2] for d in G])
    qualifying=min(FWD.values())*3>=2*Z
    if qualifying:
        assert r[1]>=2*r[0] and r[2]>=2*r[1]
        assert 45*P<=8*Z
        if lo==cap==0:
            assert 225*P<=34*Z
    return qualifying

cases=qualified=0
for r in product(range(1,6),range(1,8),range(1,13)):
    for lo,hi,cap,base in [(0,0,0,0),(1,0,0,0),(2,1,0,0),(4,2,0,0),
                           (0,0,1,0),(1,1,2,0),(2,1,2,1)]:
        qualified+=fixture(r,lo,hi,cap,base)
        cases+=1

# No-neutral Stanley rank envelope: compare exact suffix survival for all
# allowed omission-type families, not just individual star scopes.
rng=Random(81429)
tests=0
for _ in range(35):
    n=rng.randint(2,7)
    types=[rng.choice(range(7)) for _ in range(n)]
    # 0..6 interpreted as omission bit sets (exclude binary 111).
    pred=[0]*n
    for i in range(n):
        for j in range(i+1,n):
            if (types[i]&~types[j])==0 and rng.randrange(2):
                pred[j]|=1<<i
    W=[]
    for w in permutations(range(n)):
        seen=0
        for i in w:
            if pred[i]&~seen:break
            seen|=1<<i
        else:W.append(w)
    ts=sorted(set(types))
    for k in range(1<<len(ts)):
        allowed={t for i,t in enumerate(ts) if (k>>i)&1}
        freq=[0]*(n+1)
        for w in W:
            i=n
            while i and types[w[i-1]] in allowed:i-=1
            freq[n-i]+=1
        tail=[sum(freq[t:]) for t in range(n+1)]
        assert all(tail[t]**2>=tail[t-1]*tail[t+1] for t in range(1,n))
        assert all(tail[a+b]*tail[0]<=tail[a]*tail[b] for a in range(n+1)
                   for b in range(n+1-a))
        C=len(W)
        L=sum(i*f for i,f in enumerate(freq))
        A=sum(i*(i+1)//2*f for i,f in enumerate(freq))
        assert C*(C+L+A)<=(C+L)**2
        tests+=1
print("Exact high-M arithmetic passed; private cohort fixtures",cases,
      "all-bad internal majority cases",qualified,"no-neutral suffix envelopes",tests)

# Refined 2500 cutoff.
assert 4*F(19,81)<F(31,32)**2
assert F(63,95)*2500+F(31,95)+F(200,81)<F(5000,3)
assert slope*2500+constant<F(5,24)*2500
assert F(2,3)*2500>2*(20**2+4*20)
assert F(2,3)*2500-480>32**2+4*32 and F(1,32)+F(1,15)<F(1,10)
assert F(2,3)*2500-285>35**2+4*35 and F(1,35)+F(1,14)==F(1,10)
assert F(1,35)+F(1,60)<F(1,22) and 14**2+4*14==252
assert 4*60**2*F(69,1156)<30**2
assert F(1,9)/(F(2,3)-F(252,2500))+F(28,2500)==F(412906,1989375)<F(5,24)
# Exact conditional pin rises under a common lower cap in this pair.
J=lambda k:(1-F(1,4)**k)/k
r,s=2,4
p=((J(s)-J(s+r))/r-J(s+r-1)+J(s+r))/(J(r)*J(s))
assert p==F(146,2125)>F(1,15)
print('2500-cutoff refinements and exact conditional cap contrast passed.')
