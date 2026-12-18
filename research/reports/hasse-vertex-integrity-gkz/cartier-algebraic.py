#!/usr/bin/env python3
"""Replace the dense power in ABC Algorithm 1 over a prime field."""
from math import comb
from importlib import import_module
from itertools import product
from collections import defaultdict

c=import_module("cartier-coefficients")


def mul(A,B,p,rho):
    out=defaultdict(int)
    for a,x in A.items():
        for b,y in B.items():
            z=tuple(i+j for i,j in zip(a,b))
            if all(i<=j for i,j in zip(z,rho)):
                out[z]=(out[z]+x*y)%p
    return {z:w for z,w in out.items() if w}


def evaluate_in_branch(E,jet,p,rho):
    power={(0,)*len(rho):1}
    out=defaultdict(int)
    d=max((a[-1] for a in E),default=0)
    for j in range(d+1):
        a0={a[:-1]:w for a,w in E.items() if a[-1]==j}
        for a,v in mul(a0,power,p,rho).items():
            out[a]=(out[a]+v)%p
        if j<d:
            power=mul(power,jet,p,rho)
    return {a:v for a,v in out.items() if v}


def extract(E,jet,rho,b,p,*,backend="one-point"):
    n=len(b)
    # Input promises the exact rectangular jet to rho, and rho minimal
    # in the derivative Newton support as required by ABC Algorithm 1.
    E={a:v%p for a,v in E.items() if v%p}
    E_y={a[:-1]+(a[-1]-1,):w*a[-1]%p for a,w in E.items() if a[-1] and w*a[-1]%p}
    check=evaluate_in_branch(E_y,jet,p,rho)
    if set(check)!={rho}:
        raise ValueError("rho must select a nonzero minimal derivative term")
    beta=check[rho]
    P={a:w*a[-1]%p for a,w in E.items() if a[-1] and w*a[-1]%p}
    power=c.Power(E,p,backend=backend)
    dims=[max(a[j] for a in E) for j in range(n+1)]
    B=tuple(product(*(range(i+1) for i in dims)))
    while P and any(b):
        digits=tuple(v%p for v in b)+(p-1,)
        U={}
        for a in B:
            ind=tuple(p*v+w for v,w in zip(a,digits))
            w=sum(v*power.power_coeff(tuple(i-j for i,j in zip(ind,z)))
                  for z,v in P.items())%p
            if w:
                U[a]=w
        P=U
        b=tuple(v//p for v in b)
    alpha=evaluate_in_branch(P,jet,p,rho).get(rho,0)
    return alpha*pow(beta,-1,p)%p


def replay():
    # f=(x+y) sqrt(1+x-y), leading derivative 2(x+y).
    # Select rho=(1,0): rectangular jet needs only the coefficient of x.
    chart=import_module("singular-algebraic")
    tests=0
    for p in (3,5,7):
        for sgn in (-1,1):
            E,_,known=chart.fixture(-1,sgn,1)
            E={a:int(w) for a,w in E.items()}
            for b in ((0,0),(1,0),(0,1),(2,0),(1,1),(1,3),(2,5),(7,2)):
                e=known(b)
                r=extract(E,{(1,0):sgn},(1,0),b,p,backend="literal")
                assert r==c.rat.mm(e,p),(b,p,sgn,r,e)
                tests+=1
    # Catalan grammar series f=x+f² has derivative unit, valid at p=2.
    E={(0,1):1,(1,0):-1,(0,2):-1}
    for p in (2,3,5):
        for n in (1,2,3,5,7,23,69):
            assert extract(E,{},(0,),(n,),p,backend="literal")==(
                comb(2*(n-1),n-1)//n)%p
            tests+=1
    huge=2**125
    assert extract(E,{},(0,),(huge,),2,backend="literal")==1
    assert extract(E,{},(0,),(huge+1,),2,backend="literal")==0
    assert extract({(0,1):1,(1,0):-1},{},(0,),(7,),3)==0
    print(tests,"algebraic digit checks, two 126-bit queries, one actual rational-transport digit computation")

if __name__=="__main__":
    replay()
