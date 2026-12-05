#!/usr/bin/env python3
"""Exact finite controls for graph coverage and ideal equality trials."""
from itertools import combinations,product
from fractions import Fraction

def sets(n,r):
    return [sum(1<<i for i in s) for m in range(r+1) for s in combinations(range(n),m)]

def graph():
    out=0
    for n in range(2,8):
        all_= (1<<n)-1
        V=list(range(1,n))
        for f in range(1,n):
            for ell in range(n-f):
                bad=[a|b for a in sets(n,f) if a&1 for b in sets(n,ell)]
                for N in sets(n,n):
                    if N&1:continue
                    cover=all(N & (all_^a) for a in bad)
                    assert cover==(N.bit_count()>=f+ell)
                    out+=1
                k=f+ell
                masks=[sum(1<<((i-j)%n) for j in range(1,k+1)) for i in range(n)]
                assert all(N.bit_count()==k and N&(1<<i)==0 for i,N in enumerate(masks))
    return out

def parity():
    norm=0; counted=[0,0]; total=0
    for g0,g1,a,b in product(range(4),repeat=4):
        # Both shifted cells are hidden initially. Trial 1 is attributed to h0.
        tag=g0^g1
        good0=(a^b)==tag
        # After a rejection arm 0 is exposed (and a is learned); h1 is chosen.
        # A fresh equality guess is evaluated for a re-used point of h1.
        good1=(not good0) and (b==((a^tag)+1)%4)
        if good0:counted[0]+=1
        if good1:counted[1]+=1
        norm+=int(good0 or good1)
        # The forced-reject trace always has one attempt assigned to each arm.
        total+=1
    assert counted==[64,64] and Fraction(norm,total)==Fraction(2,4)
    return total

def countermodel():
    q=3; out=0
    for r in range(3):
        d=r+1
        V=list(product(range(q),repeat=d))
        for H in product(V,repeat=r):
            def aux(v):
                return tuple(sum(a*b for a,b in zip(h,v))%q for h in H)
            x=next(z for z in V[1:] if aux(z)==(0,)*r)
            for y in V:
                v=tuple((a+b)%q for a,b in zip(y,x))
                assert v!=y and aux(v)==aux(y)
                out+=1
    return out

if __name__=='__main__':
    print('Exact graph local profiles:',graph())
    print('Adaptive forced-trace parity configurations:',parity())
    print('Uncovered-arm algebraic countermodel checks:',countermodel())
