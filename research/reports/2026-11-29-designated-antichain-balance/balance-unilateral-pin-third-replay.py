#!/usr/bin/env python3
"""Exact univariate polynomial positivity, and a mixed tau=3 split fixture."""
from fractions import Fraction as F
from math import comb
from functools import lru_cache
from itertools import product, combinations

def pam(*a):
    return [sum(x[i] if i<len(x) else 0 for x in a) for i in range(max(map(len,a)))]
def mul(a,b):
    o=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):o[i+j]+=x*y
    return o
B=[-26,0,2] # 7b
p=pam(mul(mul(pam(B,[42]),pam(B,[42])),[1,-2,1]),
      [-4*v for v in mul(pam(mul(B,B),[21*c for c in B],[147]),[-1,2])])
assert p==[1364,-2728,72,368,84,-40,4]
shift=F(7,2)
coeff=[sum(q*comb(j,i)*shift**(j-i) for j,q in enumerate(p) if j>=i)
       for i in range(len(p))]
assert coeff==[F(118809,16),F(33195,4),F(7855,4),74,119,44,4]
assert min(coeff)>0 and shift**2<13

def fixture(a,c,r,s):
    T=tuple(range(6))
    D=tuple(range(6,8+a+c))
    U=tuple(range(8+a+c,8+a+c+r+s))
    z=U[-1]+1; n=z+1
    # Main lower chain, plus one each of {0,2} and {1,2}.
    om={}
    for d in D[:a]:om[d]={0}
    for d in D[a:a+c]:om[d]={0,1}
    om[D[-2]]={0,2};om[D[-1]]={1,2}
    # The upper chain has a single pair type; label 3 is never omitted.
    for u in U[:r]:om[u]={4,5}
    for u in U[r:]:om[u]={5}
    pre=[0]*n
    def add(i,j):pre[j]|=1<<i
    for G in (D[:-2],U):
        for i,j in zip(G,G[1:]):add(i,j)
    for d,u in product(D,U):add(d,u)
    for d,t in product(D,T):
        if t not in om[d]:add(d,t)
    for u,t in product(U,T):
        if t not in om[u]:add(t,u)
    add(D[0],z);add(z,U[0])   # an actual neutral coordinate with asymmetric attachments
    closure=pre[:]
    for k in range(n):
        for v in range(n):
            if closure[v]>>k&1:closure[v]|=closure[k]
    for x in D+U:
        assert om[x]=={i for i in T if not(closure[i]>>x&1 or closure[x]>>i&1)}
    assert not any(closure[i]>>z&1 or closure[z]>>i&1 for i in T)
    co=set()
    for G in (D,U):
        for A,B in combinations(set(frozenset(om[x]) for x in G),2):
            if A&B:co.update(X for X in (A,B) if len(X)==2)
    assert co=={frozenset(x) for x in ((0,1),(0,2),(1,2),(4,5))}
    M=(1<<n)-1
    def ext(p):
        @lru_cache(None)
        def rec(x):
            if x==M:return 1
            return sum(rec(x|1<<i) for i,b in enumerate(p) if not (x>>i&1) and not (b&~x))
        return rec(0)
    Z=ext(pre)
    fwd={}
    for a,b in combinations(T,2):
        q=pre[:];q[b]|=1<<a;fwd[a,b]=ext(q)
    internal=[f for (i,j),f in fwd.items() if i//3==j//3]
    ca=fwd[2,3]
    if all(3*f>2*Z for f in internal):
        assert Z<3*ca<2*Z
        return n,Z,tuple(fwd.values()),F(ca,Z)
if __name__=='__main__':
    x=fixture(25,5,8,20)
    assert x==(67,4026604384,
      (3102829488,3622006124,3628191728,3881535712,3967748032,3150531120,3160868872,
       3723072472,3904952572,2025417940,3394851436,3779876656,3391309216,3778522696,3244047832),
      F(506354485,1006651096))
    print('positive polynomial coefficients',coeff)
    print('split tau=3 fixture',x)
