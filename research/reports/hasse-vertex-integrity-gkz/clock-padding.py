#!/usr/bin/env python3
"""Width+1 modular clock padding for rank-window linear extensions."""
from functools import lru_cache
from math import comb
from importlib import import_module
import random

rat=import_module("rational-coefficients")


def schedules(pred,W,C):
    """Independent literal placement DP. Indexed sites are all distinct."""
    n=len(pred);full=(1<<n)-1
    slots=tuple(j for j,c in enumerate(C) for _ in range(c))
    @lru_cache(None)
    def rec(s,I):
        if s==len(slots):return int(I==full)
        j=slots[s]
        out=rec(s+1,I)
        for x,p in enumerate(pred):
            f=1<<x
            if not I&f and p&I==p and W[x][0]<=j<=W[x][1]:
                out+=rec(s+1,I|f)
        return out
    return rec(0,0)


def clock_poset(pred,W,C,p):
    """Return the ordinary DAG predecessors, plus the one added chain."""
    n=len(pred); full=(1<<n)-1
    at=[0]
    for c in C:
        at.append(at[-1]+p-c)
    P=list(pred)+[0]*(at[-1]+1)
    for i in range(1,at[-1]+1):
        P[n+i]|=1<<(n+i-1)
    for x,(a,b) in enumerate(W):
        P[x]|=1<<(n+at[a])
        P[n+at[b+1]]|=1<<x
    return P,tuple(range(n,n+at[-1]+1)),at


def padded(pred,W,C,p):
    n=len(pred);N=(1<<n)-1
    P,chain,a=clock_poset(pred,W,C,p)
    lowering=tuple(a[x]+1 for x,y in W)
    upper=tuple(a[y+1] for x,y in W)
    required=[P[j]&N for j in chain]
    @lru_cache(None)
    def rec(ci,I):
        if ci==len(chain):return int(I==N)
        out=rec(ci+1,I) if required[ci]&I==required[ci] else 0
        for j,x in enumerate(pred):
            f=1<<j
            if not I&f and x&I==x and lowering[j]<=ci<=upper[j]:
                out+=rec(ci,I|f)
        return out
    return rec(0,0)


def reduction(pred,W,C):
    """Exact CRT; padded() may be replaced by a general #LE oracle."""
    n=len(pred)
    S=sum(C)
    if S<n:return 0
    bound=S**n
    prs=rat.primes_after(max(n,max(C,default=0)))
    r,m=0,1
    for p in prs:
        a=(-1)**n*padded(pred,W,C,p)%p
        r+=m*((a-r)*pow(m,-1,p)%p)
        m*=p
        if m>bound:return r


def replay():
    rng=random.Random(272727)
    tests=primes=0
    for n in range(1,7):
        for i in range(32):
            P=tuple(sum((1<<j) for j in range(x) if rng.randrange(3)==0) for x in range(n))
            g=n if i%2 else rng.randint(1,5)
            C=(1,)*n if i%2 else tuple(rng.randrange(4) for j in range(g))
            W=tuple(tuple(sorted((rng.randrange(g),rng.randrange(g)))) for j in range(n))
            exact=schedules(P,W,C)
            ps=rat.primes_after(max(n,max(C)))
            for _ in range(2):
                p=next(ps)
                z=padded(P,W,C,p)
                assert (z-(-1)**n*exact)%p==0,(P,W,C,p,z,exact)
                primes+=1
            if n<=4:assert reduction(P,W,C)==exact
            tests+=1
    for p in (2,3,5,7,11,13):
        for c in range(p):
            for u in range(p):
                assert (comb(p-1-c+u,u)-(-1)**u*comb(c,u))%p==0
    print(tests,"independent windowed-poset targets;",primes,"padded residues;",
          "128 full CRT recoveries and signed binomial sequence checks")

if __name__=="__main__":
    replay()
