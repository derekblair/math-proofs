#!/usr/bin/env python3
"""Bounded carries plus one Cayley fibre per transition."""
from importlib import import_module as I
from itertools import product, count
from math import prod
from functools import lru_cache
sat=I("saturation")
ft=I("facet-transport")
raw=I("one-point-transport")
stable=I("stable-fast-fibre")


class ProductPowers:
    def __init__(self,F,p,D=2):
        # F is a tuple of lists of (distinct exponent tuple, coefficient).
        self.F=F
        self.p=p
        self.d=d=len(F[0][0][0])
        self.k=k=len(F)
        self.A=A=tuple(a+tuple(int(i==j) for i in range(k))+(1,)
                     for j,G in enumerate(F) for a,w in G)
        self.W=W=tuple(w%p for G in F for a,w in G)
        self.bound=tuple(sum(max(a[i] for a,w in G) for G in F) for i in range(d))
        self.model=raw.Compact(sat.Saturate(A))
        self.cert=None if D is None else ft.Certificate(self.model,W,p,D)
        if self.cert is not None:self.cert.step=lru_cache(512)(self.cert.step)

    @lru_cache(None)
    def digit(self,b,m):
        p=self.p
        assert all(0<=u<p for u in m)
        if any(u<0 for u in b) or any(b[i]>sum(
            a*max(t[i] for t,w in G) for a,G in zip(m,self.F)) for i in range(self.d)):
            return 0
        target=b+m+(sum(m),)
        path=stable.compressed_path(self.model,target)
        # All actual saturated Cayley columns have nonnegative group multidegree
        # and a positive group coordinate. Hence each block fits in one period.
        assert path is None or all(l<p for j,l in path[0])
        if path is None:return 0
        if self.cert is not None:
            z,_=ft.extract(self.cert,self.model,target)
        else:
            # Exact one-point fallback. The weight lift preserves group
            # exponents even for the artificial saturation columns.
            word,y=self.model.path(target)
            W=self.W+(0,)*(len(self.model.sat)-len(self.W))
            for depth in count(1):
                T=raw.g.Transport(self.model.sat,depth)
                x,_=raw.specialization(T,W,sum(y),p)
                try:
                    z=raw.rat.mm(raw.fast.apply(T,word,x),p)
                except raw.g.Unforced:
                    continue
                break
        return z*prod(ft.ff.accelerated([[(0,1)]],1,r,p)[0][0] for r in m)%p

    def signed(self,b,m):
        """Coefficient for signed integral exponents of unit polynomials."""
        if any(a<0 for a in b):return 0
        z=(0,)*self.d
        units=tuple(next((w%self.p for a,w in G if a==z),0) for G in self.F)
        if any(not w for w in units):raise ValueError("signed case needs unit constants")
        U=1
        while U<=max(b):U*=self.p
        unit_correction=prod(pow(w,(n-n%U)%(self.p-1),self.p) for w,n in zip(units,m))%self.p
        return unit_correction*self.coefficient(b,tuple(n%U for n in m))%self.p

    def coefficient(self,b,m):
        p=self.p
        z=(0,)*self.d
        if any(n<0 for n in b+m):return 0
        S={z:1}
        while any(b) or any(m):
            r=tuple(n%p for n in b)
            h=tuple(n%p for n in m)
            T={}
            for c,v in S.items():
                for e in product(*(range(C+1) for C in self.bound)):
                    u=tuple(a+p*b-a0 for a,b,a0 in zip(r,e,c))
                    w=self.digit(u,h)
                    if w:T[e]=(T.get(e,0)+v*w)%p
            S={e:w for e,w in T.items() if w}
            b=tuple(n//p for n in b)
            m=tuple(n//p for n in m)
        return S.get(z,0)


def literal(F,m,p):
    d=len(F[0][0][0])
    A={(0,)*d:1}
    for G,k in zip(F,m):
        for _ in range(k):
            B={}
            for a,v in A.items():
                for b,w in G:
                    t=tuple(x+y for x,y in zip(a,b))
                    B[t]=(B.get(t,0)+v*w)%p
            A={t:v for t,v in B.items() if v}
    return A

if __name__=="__main__":
    n=0
    F=((((0,),1),((1,),1)),(((0,),1),((1,),2)))
    for p in (3,5,7,11):
        try:T=ProductPowers(F,p)
        except stable.Unstable as e:print("guard",p,e);continue
        for m in ((p-1,p-1),(p+1,p-2),(2*p+1,p+3)):
            L=literal(F,m,p)
            for b in range(sum(m)+2):
                assert T.coefficient((b,),m)==L.get((b,),0),(p,b,m)
                n+=1
        # More than 100 base-p digits, both factors actually contribute.
        q=p**100
        for b in (0,1,q-1,q,q+1,2*q,2*q+1,2*q+2):
            L=literal(F,(1,1),p)
            assert T.coefficient((b,),(q+1,q+1))==sum(v*L.get((b-a[0]*q,),0)
                for a,v in L.items())%p
            n+=1
    bivariate=0
    H=((((0,0),1),((1,0),1),((0,1),1)),
       (((0,0),2),((1,0),3),((0,1),5)))
    for p in (7,11,13):
        T=ProductPowers(H,p)
        for m in ((p-1,p-1),(p+1,1)):
            L=literal(H,m,p)
            for b in product(range(6),repeat=2):
                assert T.coefficient(b,m)==L.get(b,0),(p,b,m)
                bivariate+=1
        # Independent check without Frobenius, by multiplying the computed
        # Taylor series by the literal denominator and comparing to the numerator.
        u,v=-p-2,p+3
        P=literal(H,(0,v),p)
        Q=literal(H,(-u,0),p)
        S={b:T.signed(b,(u,v)) for b in product(range(5),repeat=2)}
        for b in S:
            c=sum(w*S.get(tuple(x-y for x,y in zip(b,a)),0) for a,w in Q.items())%p
            assert c==P.get(b,0),(p,b,c,P.get(b,0))
            bivariate+=1
        u,v=p+1,-p-2
        P=literal(H,(u,0),p)
        Q=literal(H,(0,-v),p)
        S={b:T.signed(b,(u,v)) for b in product(range(5),repeat=2)}
        for b in S:
            c=sum(w*S.get(tuple(x-y for x,y in zip(b,a)),0) for a,w in Q.items())%p
            assert c==P.get(b,0),(p,b,c,P.get(b,0))
            bivariate+=1
    # A merged repeated factor can pass where the expanded powered polynomial fails.
    M=ProductPowers((F[0],),7)
    E=(tuple(((i,),v) for i,v in enumerate((1,2,1))),)
    try:ProductPowers(E,7)
    except stable.Unstable:pass
    else:raise AssertionError("expanded repeated factor should be rejected")
    assert all(M.coefficient((i,),(12,))==literal(E,(6,),7).get((i,),0)
               for i in range(14))
    # These fallback tests force perturbation, not an unverified
    # denominator containing a common power of p in the fast branch.
    J=((((0,),1),((1,),3)),)
    U=ProductPowers(J,5,D=None)
    V=literal(J,(9,),5)
    for a in range(8):
        assert U.coefficient((a,),(9,))==V.get((a,),0)
    J=((((1,),2),),(((0,),3),))
    U=ProductPowers(J,5,D=None)
    V=literal(J,(4,4),5)
    for a in range(7):
        assert U.coefficient((a,),(4,4))==V.get((a,),0)
    assert n>50 and bivariate>300
    print(n,"univariate coefficients, including sparse 100-digit identities;",
          bivariate,"bivariate direct/product-identity checks; 14 merged repeated-factor checks; 15 linear fallback checks")
