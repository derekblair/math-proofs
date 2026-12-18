#!/usr/bin/env python3
"""Exact individual coefficient of a multivariate rational power series."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import count, product
from importlib import import_module
from math import isqrt, lcm
import random

sat = import_module("saturation")


def primes_after(n):
    for p in count(max(2,n+1)):
        if all(p%d for d in range(2,isqrt(p)+1)):
            yield p


def mm(q,p):
    return q.numerator * pow(q.denominator,-1,p) % p


def sub(b,c):
    return tuple(i-j for i,j in zip(b,c))


def coefficient(P,H,b,*,backend="transport"):
    """P/H expanded at zero, where H(0)=1, sparse exponent->rationals."""
    zero=(0,)*len(b)
    if H.get(zero)!=1 or min(b,default=0)<0:
        raise ValueError("need denominator normalized at zero and nonnegative target")
    if any(len(a)!=len(b) or min(a,default=0)<0 for a in (*P,*H)):
        raise ValueError("inconsistent nonnegative supports required")
    P={a:Q(q) for a,q in P.items() if q and min(sub(b,a),default=0)>=0}
    if not P:
        return Q(0)
    # Removing terms outside the target box preserves its coefficient.
    # Retain zero weights in the formal configuration only when useful
    # for its own saturation; literal original inputs need not keep them.
    H={a:Q(q) for a,q in H.items() if q and min(sub(b,a),default=0)>=0}
    A=tuple(a+(1,) for a in H)
    model=sat.Saturate(A) if backend=="transport" else None
    if backend not in {"transport","literal"}:
        raise ValueError("unknown evaluator")
    D=lcm(*(q.denominator for q in (*P.values(),*H.values())))
    n=sum(b)
    scale=D**(n+1)
    sumP=sum(abs(D*q.numerator//q.denominator) for q in P.values())
    sumU=sum(abs(D*q.numerator//q.denominator) for a,q in H.items() if a!=zero)
    bound=sumP*(D+sumU)**n
    ans,mod=0,1
    for p in primes_after(max(b,default=0)):
        if not D%p:
            continue
        W=tuple(mm(q,p) for q in H.values())
        s=0
        for a,u in P.items():
            target=sub(b,a)+(p-1,)
            z=(model.eval(target,W) if model is not None else sat.literal(A,target,W))
            s=(s-mm(u,p)*mm(z,p))%p
        r=(s*(scale%p))%p
        ans+=mod*((r-ans)*pow(mod,-1,p)%p)
        mod*=p
        if mod>2*bound:
            if ans>mod//2:
                ans-=mod
            assert abs(ans)<=bound
            return Q(ans,scale)


def dynamic(P,H,b):
    """Independent coefficient recurrence with the full down-box worst case."""
    z=(0,)*len(b)
    assert H[z]==1
    tail=tuple((a,Q(q)) for a,q in H.items() if a!=z and q)
    @lru_cache(None)
    def f(c):
        if min(c, default=0)<0:
            return Q(0)
        return Q(P.get(c,0))-sum(q*f(sub(c,a)) for a,q in tail)
    return f(b)


def replay():
    rng=random.Random(312812)
    checked=0
    for dim,k in [(1,40),(2,85),(3,30)]:
        z=(0,)*dim
        exps=[a for a in product(range(3),repeat=dim) if 0<sum(a)<=3]
        for _ in range(k):
            b=tuple(rng.randrange(5) for _ in z)
            P={z:Q(rng.randint(-3,3),rng.randint(1,4))}
            P.update({a:Q(rng.randint(-3,3),rng.randint(1,5))
                      for a in rng.sample(exps,min(3,len(exps)))})
            H={a:Q(rng.randint(-4,4),rng.randint(1,6))
               for a in rng.sample(exps,min(4,len(exps)))}
            H[z]=Q(1)
            expected=dynamic(P,H,b)
            assert coefficient(P,H,b,backend="literal")==expected,(P,H,b,expected)
            checked+=1
    holeH={(0,):Q(1),(2,):Q(-1),(3,):Q(-1)}
    # The index 1 is a semigroup hole in untrimmed support (but terms can
    # be pruned from the ordinary numerator and denominator in that box).
    assert sat.Saturate(((0,1),(2,1),(3,1))).eval((1,2),(1,-1,-1))==0
    assert coefficient({(0,):Q(1)},holeH,(1,))==0
    assert coefficient({(0,):Q(1)},{(0,):Q(1),(1,):Q(1,2)},(1,))==Q(-1,2)
    assert coefficient({(0,0):Q(1)},{(0,0):Q(1),(1,0):Q(-2),(0,1):Q(-1)},(1,1))==4
    print(checked,"literal+CRT versus exact DP targets; 3 rational extraction transports and 1 genuine saturation hole")

if __name__=="__main__":
    replay()
