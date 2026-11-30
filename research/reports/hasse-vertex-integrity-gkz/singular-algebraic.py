#!/usr/bin/env python3
"""Desingularize one supplied scalar algebraic branch by a shifted radial chart."""
from itertools import product
from importlib import import_module
from fractions import Fraction as Q
from math import comb
from collections import defaultdict

p=import_module("parikh-automata")
rat=import_module("rational-coefficients")


def clean(A):
    return {a:Q(c) for a,c in A.items() if c}


def add(A,B):
    C=defaultdict(int,A)
    for a,b in B.items():
        C[a]+=b
    return clean(C)


def scale(A,c):
    return clean({a:c*v for a,v in A.items()})


def power(A,k,dim,limit=None):
    C={(0,)*dim:1}
    for _ in range(k):
        C=p.mul(C,A)
        if limit is not None:
            C={a:v for a,v in C.items() if sum(a)<=limit}
    return C


def derivative_at(P,J,d,bound):
    C={}
    for a,c in P.items():
        if a[-1]:
            b=a[-1]-1
            M=power(J,b,d,bound)
            C=add(C,{tuple(x+y for x,y in zip(a[:-1],k)):c*a[-1]*v
                     for k,v in M.items() if sum(a[:-1])+sum(k)<=bound})
    return C


def direction(D,d,r):
    for c in product(range(r+1),repeat=d):
        if sum(v*prod_int(c,a) for a,v in D.items()):
            return c
    raise ArithmeticError("nonzero derivative jet missing")


def prod_int(c,a):
    ans=1
    for v,w in zip(c,a):
        ans*=v**w
    return ans


def linear_powers(a,C):
    """Coefficients of (C+z)^a."""
    for b in product(*(range(j+1) for j in a)):
        n=1
        for x,u,v in zip(C,a,b):
            n*=comb(u,v)*x**(u-v)
        if n:
            yield b,n


def radial_chart(P,J,d,bound):
    deriv=derivative_at(P,J,d,bound)
    if not deriv:
        raise ValueError("jet does not expose a nonzero derivative within its promised bound")
    r=min(map(sum,deriv))
    C=direction({a:c for a,c in deriv.items() if sum(a)==r},d,r)
    # All subsequent polynomials have variable order (t,z...,u).
    G=defaultdict(int)
    for a,v in J.items():
        if sum(a)<=r:
            for b,n in linear_powers(a,C):
                G[(sum(a),)+b+(0,)]+=v*n
    G[(r+1,)+(0,)*d+(1,)]=1
    Q0={}
    for a,w in P.items():
        E={(sum(a[:-1]),)+b+(0,):v*w for b,v in linear_powers(a[:-1],C)}
        Q0=add(Q0,p.mul(E,power(G,a[-1],d+2)))
    if any(k[0]<2*r+1 for k in Q0):
        raise ValueError("jet incompatible with the supplied branch polynomial")
    E={(a[0]-2*r-1,)+a[1:]:v for a,v in Q0.items()}
    l=E.get((0,)+(0,)*d+(1,),0)
    if not l:
        raise ArithmeticError("direction unexpectedly singular")
    u0=-E.get((0,)*(d+2),0)/l
    K=defaultdict(int)
    for a,w in E.items():
        for j in range(a[-1]+1):
            K[a[:-1]+(j,)]+=w*comb(a[-1],j)*u0**(a[-1]-j)
    K=clean(K)
    assert not K.get((0,)*(d+2),0) and K[(0,)*(d+1)+(1,)]==l
    return r,C,Q(u0),K


def furstenberg(K):
    """The scalar implicit Furstenberg lift after subtracting the origin."""
    d=len(next(iter(K)))-1
    H={}
    P={}
    for a,v in K.items():
        assert sum(a)>0
        H[a[:-1]+(sum(a)-1,)]=v
        if a[-1]:
            P[a[:-1]+(sum(a),)]=v*a[-1]
    o=H[(0,)*(d+1)]
    return scale(P,1/o),scale(H,1/o)


def extract(P,J,b,bound,*,backend="transport"):
    d=len(b)
    if sum(b)<=bound:
        return Q(J.get(b,0))
    r,_,u0,K=radial_chart(P,J,d,bound)
    k=(sum(b)-r-1,)+b
    # For targets above the jet bound, the polynomial/trivial correction
    # vanishes because b has positive total degree in direction variables.
    A,H=furstenberg(K)
    if backend=="down-box":
        return rat.dynamic(A,H,k+(sum(k),))
    return rat.coefficient(A,H,k+(sum(k),),backend=backend)


def sqrt_coeff(n):
    c=Q(1)
    for j in range(1,n+1):
        c*=Q(3-2*j,2*j)
    return c


def fixture(a,sign,jet_bound):
    """f=(x+y) * sign * sqrt(1+x+a*y)."""
    def known(uv):
        x,y=uv
        n=x+y-1
        if n<0:return Q(0)
        z=Q(0)
        if x:z+=comb(n,y)*a**y
        if y:z+=comb(n,y-1)*a**(y-1)
        return sign*sqrt_coeff(n)*z
    base={(2,0):1,(1,1):2,(0,2):1}
    prod=p.mul(base,{(0,0):1,(1,0):1,(0,1):a})
    P={a+(0,):-v for a,v in prod.items()}
    P[(0,0,2)]=1
    J={a:known(a) for a in product(range(jet_bound+1),repeat=2)
       if sum(a)<=jet_bound and known(a)}
    return clean(P),clean(J),known


def replay():
    full=0
    for a in (-2,-1,0,1,2):
        for sgn in (-1,1):
            P,J,known=fixture(a,sgn,1)
            k,C,u0,H=radial_chart(P,J,2,1)
            assert k==1 and C==(0,1) and u0==Q(a*sgn,2)
            for b in ((0,2),(1,1),(2,0),(2,1),(1,2),(0,3),(3,0),(2,2)):
                v=extract(P,J,b,1,backend="down-box")
                assert v==known(b),(a,sgn,b,v,known(b))
                full+=1
    # High-multiplicity collision: f^2=x^6(1+x), f starts at x^3.
    P={(0,2):Q(1),(6,0):Q(-1),(7,0):Q(-1)}; J={(3,):Q(1)}
    assert radial_chart(P,J,1,3)[0]==3
    assert extract(P,J,(4,),3,backend="literal")==Q(1,2)
    # Direct actual rational transport also covers a higher-order singularity
    # whose input branch is a polynomial: y^2=x^2, positive jet.
    assert extract({(0,2):1,(2,0):-1},{(1,):1},(2,),1)==0
    print(full,"singular two-variable branch targets; one order-three Wilson+CRT and one actual exact transport")

if __name__=="__main__":
    replay()
