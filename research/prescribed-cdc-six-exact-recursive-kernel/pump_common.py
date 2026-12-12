#!/usr/bin/env python3
from functools import lru_cache
from itertools import product, combinations
from random import Random

rng=Random(12266946179)
def tau(w):p,v=w;return p,p^v
def combine(P,Q):
    n={(v^b,p^a^b) for (p,v),(a,b) in product(P,Q)}
    return frozenset(n|{tau(w) for w in n})
@lru_cache(None)
def F(T):
    if isinstance(T,int):return frozenset({(0,1<<T)})
    return combine(F(T[0]),F(T[1]))
@lru_cache(None)
def S(T):
    if isinstance(T,int):return 1<<T
    return S(T[0])|S(T[1])
def E(T):return 1 if isinstance(T,int) else E(T[0])+E(T[1])
def update(c,s):
    a,b=c;d,e=s
    return min(4,a+d,1+b+e),min(4,b+e,1+a+d)
@lru_cache(None)
def C(T,mask):
    if isinstance(T,int):
        r=(mask>>T)&1
        return (r,1-r)
    p,q=T
    return update(C(p,mask),C(q,mask))
def summary(T):
    return F(T),S(T),tuple(C(T,m) for m in range(1,32))
def order(K):
    return isinstance(K,int) or all(order(H) for H in K)
def build(a):
    if len(a)==1:return a[0]
    j=rng.randrange(1,len(a))
    return build(a[:j]),build(a[j:])
def mk(mask,extra=1):
    y=[i for i in range(6) if mask>>i&1]
    a=y+rng.choices(y,k=extra)
    rng.shuffle(a)
    return build(a)
def positions(mask):return [i for i in range(6) if mask>>i&1]
def pure(P,i,j):
    d=(1<<i)^(1<<j)
    return {(p^d,v) for p,v in P}==P and {(p,v^d) for p,v in P}==P
def noK(P):
    return not any(pure(P,i,j) for i,j in combinations(range(6),2))

def brute(T,m):
    """Independent enumerate cuts at actual occurrences, including stem."""
    ed=[];forced={}
    def go(t,k):
        if isinstance(t,int):forced[k]=(m>>t)&1
        else:
            for i,c in enumerate(t):
                ch=k+(i,);ed.append((k,ch));go(c,ch)
    go(T,())
    nodes=sorted({v for e in ed for v in e}|{()})
    free=[v for v in nodes if v not in forced]
    best=[999,999]
    for vals in product(range(2),repeat=len(free)):
        a=forced|dict(zip(free,vals))
        s=sum(a[u]!=a[v] for u,v in ed)
        for p in range(2):
            best[p]=min(best[p],s+(p!=a[()]))
    return tuple(min(4,b) for b in best)

