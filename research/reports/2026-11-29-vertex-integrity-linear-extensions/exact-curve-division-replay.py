#!/usr/bin/env python3
"""Singular recurrence evaluated with exact divisions over Z[z]."""
from collections import defaultdict
from math import comb, factorial


def const(x):
    return {0:x} if x else {}


def add(*args):
    r=defaultdict(int)
    for a in args:
        for j,c in a.items():
            r[j]+=c
    return {j:c for j,c in r.items() if c}


def scale(a,c):
    return {j:c*x for j,x in a.items() if c*x}


def mul(a,b):
    r=defaultdict(int)
    for i,x in a.items():
        for j,y in b.items():
            r[i+j]+=x*y
    return {j:c for j,c in r.items() if c}


def divide(a,b):
    assert b
    deg=max(b); top=b[deg]
    rem=a.copy(); out={}
    while rem:
        e=max(rem)
        assert e>=deg
        v,z=divmod(rem[e],top)
        assert z==0
        j=e-deg
        out[j]=v
        for i,x in b.items():
            k=i+j
            rem[k]=rem.get(k,0)-v*x
            if not rem[k]:del rem[k]
    assert mul(b,out)==a
    return out


def falling(a,j):
    r=const(1)
    for i in range(j): r=mul(r,add(a,const(-i)))
    return r


def init(a,b,j,H):
    out={}
    for h in range(j+1):
        den=factorial(j-h)*factorial(h)*(j+1)
        assert H%den==0
        out=add(out,scale(mul(falling(a,j-h),falling(b,h)),(-1)**h*(H//den)))
    return out


def direct(a,b,j):
    return sum((-1)**h*comb(a,j-h)*comb(b,h) for h in range(j+1)
               if h<=b and j-h<=a)


def value(f,z):
    return sum(a*z**i for i,a in f.items())


def solve(na,nb):
    m=na+nb
    # Factorials cover the denominator from the two integer binomials
    # and the degree-j monomial moment: j! | m!, j+1 | (m+1)!.
    H=factorial(m)*factorial(m+1)
    a=add(const(na),{1:1}); b=add(const(nb),{3:1})
    diff=add(a,scale(b,-1)); sm=add(a,b)
    P=[init(a,b,j,H) for j in range(min(3,m)+1)]
    singular=0
    for j in range(3,m):
        penalty=scale(mul(diff,add(sm,const(-j-2))),j-2)
        lead=scale(penalty,(j+1)*(j+2))
        assert lead
        singular+=value(lead,0)==0
        num=mul(penalty,add(scale(mul(diff,P[j]),j+1),
                            scale(mul(add(const(j-1),scale(sm,-1)),P[j-1]),j)))
        P.append(divide(num,lead))
    for j,poly in enumerate(P):
        for z in [0,1,2]:
            ans=value(poly,z)
            assert ans*(j+1)==H*direct(na+z,nb+z**3,j)
    return sum(value(poly,0) for poly in P),singular


def main():
    singular=0
    for na in range(10):
        for nb in range(10):
            val,bad=solve(na,nb)
            singular+=bad
    print(f'100 exact integer-polynomial recurrence traversals; {singular} truly zero target divisors bypassed')


if __name__=='__main__':
    main()
