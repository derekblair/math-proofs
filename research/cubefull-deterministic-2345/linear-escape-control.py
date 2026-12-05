#!/usr/bin/env python3
"""Standard-library exact branch controls for cubefull derandomization."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import gcd, isqrt


def primes_below(n):
    return [p for p in range(2, n)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def get_nonresidue(p, q, cutoff):
    if (p-1) % q:
        return None, False
    m = isqrt(p)+1
    for z in range(2, cutoff+1):
        if z % p and pow(z, (p-1)//q, p) != 1:
            return z, False
    for z in range(-m, m+1):
        if z % p and pow(z % p, (p-1)//q, p) != 1:
            return z % p, True
    raise AssertionError((p,q))


def prime_roots(a, q, p, z):
    if (p-1) % q:
        return {pow(a, pow(q,-1,p-1),p)}
    qpart, m = 1, p-1
    while m % q == 0:
        qpart *= q
        m //= q
    aq = pow(a, m*pow(m,-1,qpart),p)
    am = a*pow(aq,-1,p)%p
    gen = pow(z,m,p)
    assert pow(gen,qpart//q,p) != 1 and pow(gen,qpart,p) == 1
    qgen = pow(gen,qpart//q,p)
    e, scale = 0, 1
    while scale < qpart:
        target = pow(aq*pow(gen,-e,p)%p,qpart//(q*scale),p)
        match, = [d for d in range(q) if pow(qgen,d,p)==target]
        e += scale*match
        scale *= q
    if e % q:
        return set()
    complement = pow(am,pow(q,-1,m),p)
    return {complement*pow(gen,e//q+d*qpart//q,p)%p for d in range(q)}


def convergents(a):
    n,d=a.numerator,a.denominator
    p0,p1,q0,q1=0,1,1,0
    while d:
        k,n,d=n//d,d,n%d
        p0,p1,q0,q1=p1,k*p1+p0,q1,k*q1+q0
        yield F(p1,q1)


def list_ratios(lo,hi,A,C):
    # lo, hi normalized; the actual fraction is lo*A/C at left.
    steps=max(1, (8*A*C*(hi-lo)).__ceil__())
    delta=(hi-lo)/steps
    hits=set()
    for j in range(steps):
        left,right=lo+j*delta,lo+(j+1)*delta
        for x in convergents((left+right)*A/(2*C)):
            if A<=x.numerator<2*A and C<=x.denominator<2*C and left<=x*C/A<=right:
                hits.add(x)
    return hits


def checking():
    roots=escapes=0
    for p,q in product(primes_below(101),(2,3,5)):
        z,escape=get_nonresidue(p,q,2)
        escapes+=escape
        truth=[set() for _ in range(p)]
        for x in range(1,p):
            truth[pow(x,q,p)].add(x)
        for a in range(1,p):
            assert prime_roots(a,q,p,z)==truth[a],(p,q,a)
            roots+=1
    fairs=0
    bands=[(F(1,2),F(2)),(F(4,7),F(7,6)),(F(8,9),F(10,9)),(F(1),F(1)),
           (F(1)-F(1,997),F(1)+F(1,997)),(F(3,2),F(3,2))]
    for A,C in product(range(1,13),repeat=2):
        for lo,hi in bands:
            literal={F(a,c) for a in range(A,2*A) for c in range(C,2*C)
                     if gcd(a,c)==1 and lo<=F(a*C,c*A)<=hi}
            assert list_ratios(lo,hi,A,C)==literal,(A,C,lo,hi)
            fairs+=1
    contacts=0
    for p,q in permutations((3,4,5),2):
        for J in range(1,7):
            for A,B in ((1,J),(J,1)):
                E=[q*i-p*j for i in range(A+1) for j in range(B+1)]
                assert len(set(E))==2*(J+1)
                # Euler-derivative Vandermonde determinant (exact). Inverse
                # bounded uniformly on the fixed positive parameter compact.
                det=1
                for a,b in combinations(E,2):
                    det*=b-a
                assert det
                contacts+=1
    assert (roots,escapes,fairs,contacts)==(3105,13,864,72),(roots,escapes,fairs,contacts)
    print('prime-root checks',roots,'signed fallback uses',escapes,
          'Farey boxes',fairs,'Euler Vandermonde checks',contacts)


if __name__=='__main__':
    checking()
