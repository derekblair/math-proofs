#!/usr/bin/env python3
"""Exact controls for three scoped barriers in cubefull gap-row recovery."""
from fractions import Fraction as F
from itertools import permutations, product
from math import gcd


def local():
    rows=ratios=fibres=0
    for ell,k in ((2,1),(2,2),(2,3),(3,1),(3,2),(5,1),(5,2),(7,1),(7,2)):
        m=ell**k
        units=[a for a in range(m) if gcd(a,m)==1]
        phi=len(units)
        for p,q in permutations((3,4,5),2):
            radial=[0]*m
            for c,d in product(units,repeat=2):
                radial[pow(c,p,m)*pow(d,q,m)%m]+=1
            assert all(radial[u]==phi for u in units)
            fibres+=phi
            for K,L in ((1,1),(1,ell),(ell,1),(2%ell or 1,3%ell or 1)):
                allowed=0
                for x,y in product(units,repeat=2):
                    U=(K*pow(x,p,m)*pow(y,q,m)-L)%m
                    via_gap=sum(radial[v] for v in units if U*v%m==1)
                    assert via_gap==(phi if gcd(U,m)==1 else 0)
                    allowed+=via_gap>0
                    ratios+=1
                legitimate=phi*phi
                if K%ell and L%ell:
                    legitimate-=phi*phi//(ell-1)
                assert allowed==legitimate
                rows+=1
    return rows,ratios,fibres


def valuation(x,p):
    x=F(x)
    assert x
    u,v=x.numerator,x.denominator
    i=0
    while u%p==0:
        i+=1
        u//=p
    while v%p==0:
        i-=1
        v//=p
    return i


def runge():
    checked=0
    for r,p,q in ((r,p,q) for r in (2,3,5,7,11) for p,q in permutations((3,4,5),2)):
        for a,b,c,d in ((r,1,1,1),(13*r,17,19,23),(29*r,31,37,41)):
            U,V=a**p*b**q,c**p*d**q
            assert gcd(U,V)==1
            K=0 if V==1 else pow(U,-1,V)
            L=(K*U-1)//V
            while K<=0 or L<=0 or K%r==0:
                K+=V
                L+=U
            assert K*U-L*V==1 and K%r and L%r
            X,Y=F(a,c),F(b,d)
            B=X*X*(1+r*Y*Y)+r*Y*Y
            assert B>0 and valuation(B,r)==1
            # Distinct double-cover branch divisors: Y²=-1/r or B/r.
            assert -F(1,r)!=B/r and B/r!=0
            t=F(L,K)
            m=pow(p,-1,q)
            n=(1-p*m)//q
            assert m*p+n*q==1
            # The rational coefficients of z^(2p) G(t^m z^q,t^n z^(-p)).
            coeff={2*(p+q):t**(2*m), 2*q:r*t**(2*(m+n)), 0:r*t**(2*n), 2*p:-B}
            assert len(coeff)==4
            assert valuation(coeff.pop(2*(p+q)),r)==0
            assert valuation(coeff[0],r)==1
            assert all(valuation(x,r)>=1 for x in coeff.values())
            checked+=1
    return checked


def triangular():
    # Choose K at or below C^p D^q exactly, test all maximal and smaller
    # divisibility layers with explicit exact integer quotient numerator.
    checked=0
    for p,q in permutations((3,4,5),2):
        for C,D in product(range(2,6),repeat=2):
            k0=C**p*D**q
            for K in (k0//2,k0,k0-1):
                for m,i,j in product(range(1,5),range(10),range(10)):
                    for k in range(1+min(m,i//p,j//q)):
                        assert C**i*D**j>=K**k
                        checked+=1
    return checked


if __name__=='__main__':
    print('unit-torus rows, literal ratios, radial group fibres:',local())
    print('planted smooth genus-one Eisenstein polar divisors:',runge())
    print('triangular modular determinant factors:',triangular())
