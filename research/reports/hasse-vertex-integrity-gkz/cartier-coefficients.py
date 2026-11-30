#!/usr/bin/env python3
"""Compute an arbitrary binary-index rational-series coefficient over a prime field."""
from importlib import import_module
from itertools import product
from math import comb
from fractions import Fraction as Q
import random

sat=import_module("saturation")
rat=import_module("rational-coefficients")
fast=import_module("balanced-transport")
one=import_module("one-point-transport")


class Power:
    """Selected coefficients of H^(p-1); H need not be a unit."""
    def __init__(self,H,p,*,backend="one-point"):
        self.p=p
        self.W=tuple(v%p for v in H.values())
        self.A=tuple(a+(1,) for a in H)
        self.model=sat.Saturate(self.A) if backend in {"transport","balanced","one-point"} else None
        if backend=="one-point":
            self.model=one.Compact(self.model)
        self.backend=backend
        self.cache={}

    def power_coeff(self,b):
        if min(b,default=0)<0:
            return 0
        if b not in self.cache:
            beta=b+(self.p-1,)
            if self.backend=="harvey":
                F=tuple((a[:-1],w) for a,w in zip(self.A,self.W))
                self.cache[b]=import_module("harvey-selected").selected(F,b,self.p-1,self.p)
                return self.cache[b]
            if self.backend=="one-point":
                self.cache[b]=-one.residue(self.model,beta,self.W,self.p)%self.p
                return self.cache[b]
            if self.backend=="balanced":
                z=fast.value(self.model,beta,self.W)
            elif self.backend=="transport":
                z=self.model.eval(beta,self.W)
            else:
                z=sat.literal(self.A,beta,self.W)
            self.cache[b]=-rat.mm(z,self.p)%self.p
        return self.cache[b]

class Sections(Power):
    def __init__(self,H,p,*,backend="one-point"):
        super().__init__(H,p,backend=backend)
        self.d=len(self.A[0])-1
        assert H.get((0,)*self.d)==1
        self.degree=max(map(sum,H))
        self.B=tuple(a for a in product(range(self.degree+1),repeat=self.d)
                     if sum(a)<=self.degree)

    def apply(self,P,r):
        p=self.p
        out={}
        for a in self.B:
            idx=tuple(p*x+y for x,y in zip(a,r))
            v=sum(w*self.power_coeff(rat.sub(idx,u)) for u,w in P.items())%p
            if v:
                out[a]=v
        return out

    def inverse_coeff(self,b):
        p=self.p
        P={(0,)*self.d:1}
        while P and any(b):
            digits=tuple(i%p for i in b)
            P=self.apply(P,digits)
            b=tuple(x//p for x in b)
        return P.get((0,)*self.d,0)


def coefficient(P,H,b,p,*,backend="one-point"):
    d=len(b)
    zero=(0,)*d
    unit=H.get(zero,0)%p
    if not unit:
        raise ValueError("denominator must be a unit at the origin")
    inv=pow(unit,-1,p)
    H={a:(v*inv)%p for a,v in H.items() if v%p}
    engine=Sections(H,p,backend=backend)
    return sum(v*inv*engine.inverse_coeff(rat.sub(b,a)) for a,v in P.items()
               if all(i>=j for i,j in zip(b,a)))%p


def lucas(n,k,p):
    r=1
    while n or k:
        r=r*comb(n%p,k%p)%p
        n//=p;k//=p
    return r


def replay():
    rng=random.Random(654362)
    checks=0
    for d in (1,2,3):
        zero=(0,)*d
        basis=tuple(a for a in product(range(3),repeat=d) if 0<sum(a)<=3)
        for _ in range(40):
            H={a:rng.randint(-4,4) for a in rng.sample(basis,min(4,len(basis)))}
            H[zero]=1
            P={zero:rng.randint(-4,4)}
            P.update({a:rng.randint(-4,4) for a in rng.sample(basis,min(2,len(basis)))})
            b=tuple(rng.randrange(8) for _ in zero)
            p=rng.choice((2,3,5,7))
            exact=rat.dynamic(P,H,b)
            got=coefficient(P,H,b,p,backend="literal")
            assert got==rat.mm(exact,p),(P,H,b,p,got,exact)
            checks+=1
    H={(0,0):1,(0,1):-1,(1,0):-1}
    m=2**180+2**40+1;n=2**160+2**30+2
    assert coefficient({(0,0):1},H,(m,n),2,backend="literal")==lucas(m+n,m,2)==1
    assert coefficient({(0,0):1},H,(m,n+1),2,backend="literal")==lucas(m+n+1,m,2)==0
    assert coefficient({(0,0):1},H,(5,3),3)==comb(8,5)%3
    print(checks,"modular digit targets; two 181-bit indices; one actual rational-transport digit computation")

if __name__=="__main__":
    replay()
