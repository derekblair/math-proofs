#!/usr/bin/env python3
"""Exact fixed-gap and exceptional-prime controls for split quadratics."""
from fractions import Fraction
from math import isqrt
from random import Random


def root(n,e):
    assert n>=0 and e>=1
    a,b=0,1<<((n.bit_length()+e-1)//e)
    while b-a>1:
        t=(a+b)//2
        if t**e<=n:a=t
        else:b=t
    return a


def convergents(x):
    a,b=x.numerator,x.denominator
    p0,p1,q0,q1=0,1,1,0
    while b:
        h,a,b=a//b,b,a%b
        p0,p1,q0,q1=p1,h*p1+p0,q1,h*q1+q0
        yield p1,q1


def integer_roots(a,b,c):
    if not a:
        assert b or c
        return [-c//b] if b and (-c)%b==0 else []
    d=b*b-4*a*c
    if d<0:return []
    v=isqrt(d)
    if v*v!=d:return []
    return [u//(2*a) for u in {-b+v,-b-v} if u%(2*a)==0]


def fixed_pair(A,B,c,Y,k):
    ret=set()
    for g in range(1,root(c,k)+1):
        if c%(g**k):continue
        C=c//(g**k);Q=root(Y//(B*g**k),k)
        if not Q:continue
        def keep(p,q):
            if p>0 and 0<q<=Q and B*q**k-A*p**k==C:
                ret.add((g*p,g*q))
        S=32*Q*Q
        r=Fraction(root(B*S**k//A,k),S)
        if k>=3:
            for q in range(1,min(Q,4*C)+1):
                n=B*q**k-C
                if n>0 and n%A==0:
                    keep(root(n//A,k),q)
            for p,q in convergents(r):
                if q>Q:break
                keep(p,q)
        else:
            L=1
            while L<=Q:
                a,b=0,1
                for x,y in convergents(r):
                    if y>L:break
                    a,b=x,y
                assert abs(b*r-a)<=Fraction(1,L)
                for h in range(-C-4,C+5):
                    for q in integer_roots(B*b*b-A*a*a,-2*A*a*h,-A*h*h-C*b*b):
                        if L<=q<2*L and (a*q+h)%b==0:
                            keep((a*q+h)//b,q)
                L*=2
    return ret


def factor(n):
    assert n>=1
    out={}
    p=2
    while p*p<=n:
        while n%p==0:out[p]=out.get(p,0)+1;n//=p
        p=3 if p==2 else p+2
    if n>1:out[n]=out.get(n,0)+1
    return out


if __name__=="__main__":
    rng=Random(199161)
    checks=plants=0
    for k in (2,3,4,5):
        for i in range(300):
            A,B,c,Y=rng.randrange(1,61),rng.randrange(1,61),rng.randrange(1,31),rng.randrange(100,1000000)
            expected=set()
            for q in range(1,root(Y//B,k)+1):
                y=B*q**k-c
                if y>0 and y%A==0 and (p:=root(y//A,k))**k*A==y:
                    expected.add((p,q))
            assert expected==fixed_pair(A,B,c,Y,k),(A,B,c,Y,k,expected)
            checks+=1
        for j in range(2,15):
            # A=B=1 plants a near-consecutive pair and then tests gcd reduction too.
            p,q=j,j+1
            g=1+j%3
            p*=g;q*=g
            C=q**k-p**k
            # Avoid enormous literal small-denominator runs outside the intended fixed-gap model.
            assert (p,q) in fixed_pair(1,1,C,q**k,k)
            plants+=1

    cases=[(1,0,-1),(2,4,0),(3,3,-6),(6,11,3),(10,1,-2)]
    # Only square discriminants, nonzero.
    fact_checks=0
    for a,b,c in cases:
        d=isqrt(b*b-4*a*c)
        assert d*d==b*b-4*a*c and d>0
        exceptional=set(factor(2*a*d))
        for t in range(1,1001):
            L,R=2*a*t+b-d,2*a*t+b+d
            n=a*t*t+b*t+c
            if L<=0 or n<=0:continue
            assert L*R==4*a*n
            F,G,H=map(factor,(L,R,n))
            for k in (2,3,4,5):
                tested=all(e>=k for p,e in F.items() if p not in exceptional)
                tested &= all(e>=k for p,e in G.items() if p not in exceptional)
                tested &= all(e>=k for p,e in H.items() if p in exceptional)
                assert tested==all(e>=k for e in H.values())
                fact_checks+=1
    print(checks,"literal fixed-gap pair checks;",plants,"positive planted cases;",fact_checks,"factor tests.")
