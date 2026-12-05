#!/usr/bin/env python3
"""Finite independent checks for the public-refresh audit boundary."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product

def dist(a,b):
    return sum(c!=d for c,d in zip(a,b))

def splice(a,b,ix):
    return tuple(y if i in ix else x for i,(x,y) in enumerate(zip(a,b)))

def full_radius_controls():
    q,n,r=5,5,2
    C=[tuple((a+b*x)%q for x in range(n)) for a,b in product(range(q),repeat=r)]
    tested=0
    for a,b in combinations(C,2):
        D=[i for i in range(n) if a[i]!=b[i]]
        assert len(D)>=n-r+1
        for e in (0,1):
            for ix in combinations(D,e+1):
                for u in (splice(a,b,ix),splice(b,a,ix)):
                    assert min(dist(u,c) for c in C)>e
                tested+=1
    # Tight general distance boundary: two binary repetition words at d=2e+1
    # and e=1 have radius-1 neighborhoods covering every input.
    CB=[(0,0,0),(1,1,1)]
    assert max(min(dist(v,c) for c in CB) for v in product(range(2),repeat=3))==1
    return tested

def tape_view(x,spec):
    n=len(x); fair=range(2); table=Counter()
    for coins in product(fair,repeat=n+1):
        out=[coins[-1]]
        # Each local coin is reused in two passes. Messages are conditional
        # on the already public prefix, not independent within a party.
        for d in range(2):
            for i in range(n):
                bit=x[i] if (sum(out)+spec+i+d)%4 else 1-x[i]
                if (sum(out)+d+2*i+spec)%3==0: bit^=coins[i]
                out.append(bit)
        out.append(int((out[1]+out[2]+out[3]+spec)%3==0))
        table[tuple(out)]+=1
    return table

def interactive_controls():
    C=[(0,0,0),(1,1,1)]
    X=list(product(range(2),repeat=3))
    q=16; checks=0
    for seed in range(30):
        P={x:tape_view(x,seed) for x in X}
        T=set().union(*(set(v) for v in P.values()))
        eps=max(F(sum(P[x][t] for t in T if t[-1]),q) for x in X if x not in C)
        delta=max(F(sum(P[x][t] for t in T if not t[-1]),q) for x in C)
        tv=F(sum(abs(P[C[0]][t]-P[C[1]][t]) for t in T),q*2)
        assert tv>=1-eps-delta
        for a,b in combinations(X,2):
            for i in range(3):
                c,d=splice(a,b,{i}),splice(b,a,{i})
                for t in T:
                    assert P[a][t]*P[b][t]==P[c][t]*P[d][t]
                    checks+=1
        assert all(sum(p.values())==q for p in P.values())
    return checks

def certificate_controls():
    tested=0
    for n in range(24):
        for f in range(n+3):
            for t in range(n+3):
                Q=[q for q in range(n+1) if q<=n-f and n+f<2*q and t+f<=q]
                assert bool(Q)==(3*f<n and t+2*f<=n)
                if Q: assert min(Q)==max((n+f)//2+1,t+f)
                tested+=1
    for n in range(1,8):
        for q in range(n+1):
            Cs=[set(c) for c in combinations(range(n),q)]
            assert min(len(s&r) for s in Cs for r in Cs)==max(0,2*q-n)
    return tested

if __name__=='__main__':
    print('Radius-splice rational controls:',full_radius_controls())
    print('Exact interactive likelihood-product checks:',interactive_controls())
    print('Exact certificate-parameter checks:',certificate_controls())
    print('Repetition boundary and set-intersection controls passed.')
