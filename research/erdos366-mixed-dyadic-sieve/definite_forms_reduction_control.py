#!/usr/bin/env python3
"""Exact literal check of the signed-coordinate and valuation reduction."""
from itertools import product
from math import isqrt
from sympy import factorint

def full(N,k):
    return all(e>=k for e in factorint(N).values())

def reduced(a,b,c,D,X,k):
    delta=4*a*c-b*b
    assert delta>0
    h=1;A=1
    for p,e in factorint(delta).items():
        h*=int(p)**(e//2); A*=int(p)**(e%2)
    assert A*h*h==delta
    lim=4*a*X
    if delta*D*D>lim:return set(),0,0
    M=isqrt(lim-delta*D*D);out=set();neg=zero=0
    denom=factorint(4*a)
    for T in range(-M,M+1):
        if T<=b*D or (T-b*D)%(2*a):continue
        n=T*T+A*(h*D)**2
        v=factorint(n)
        assert all(v.get(p,0)>=j for p,j in denom.items())
        if all(e-denom.get(p,0)==0 or e-denom.get(p,0)>=k for p,e in v.items()):
            out.add((T-b*D)//(2*a))
            neg+=T<0;zero+=T==0
    return out,neg,zero

def literal(a,b,c,D,X,k):
    # By completing the square, any t larger than this loose bound is impossible.
    B=abs(b)*D+2*isqrt(a*X)+2
    return {t for t in range(1,B+1) if (n:=a*t*t+b*t*D+c*D*D)<=X and full(n,k)}

if __name__=="__main__":
    forms=[(1,0,5),(2,2,3),(2,-6,7),(3,-7,8),(7,12,11),(7,-12,11),
           (3,-18,28),(12,-24,13),(2,-3,4),(1,1,1)]
    n=neg=zero=0
    for (a,b,c),D,X,k in product(forms,range(1,10),[16,64,250],[2,3,4]):
        out,m,z=reduced(a,b,c,D,X,k)
        assert out==literal(a,b,c,D,X,k),(a,b,c,D,X,k,out)
        n+=1;neg+=m;zero+=z
    assert neg and zero
    print(n,"exact form controls;",neg,"negative-coordinate and",zero,"zero-coordinate accepted instances")
