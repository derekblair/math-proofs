#!/usr/bin/env python3
"""Selected Cartier transitions in Z/p^a, with bounded denominator exponent."""
from itertools import count, product
from importlib import import_module
from math import comb
import random

one=import_module("one-point-transport")
g=import_module("moments")
sat=import_module("saturation")
fast=import_module("balanced-transport")
rat=import_module("rational-coefficients")


def sub(x,y):return tuple(a-b for a,b in zip(x,y))


def poly_mul(A,B,q):
    C={}
    for a,x in A.items():
        for b,y in B.items():
            c=tuple(a+b for a,b in zip(a,b))
            C[c]=(C.get(c,0)+x*y)%q
    return {a:v for a,v in C.items() if v}


def integral_power_coeff(model,b,W,q,*,force=False):
    """Compute m! times the exact saturated lifted fibre, then reduce."""
    assert all(col[-1]==1 for col in model.A)
    opt=model.path(b)
    if opt is None:return 0
    path,target=opt
    if not path:return 1
    m=b[-1]
    if m<0:raise ValueError("negative exponent")
    B=sum(target)
    W=tuple(int(a)%q for a in W)+(0,)*(len(model.sat)-len(W))
    # The proven fast variant forms this factorial by binary splitting.
    fac=fast.binary_product(range(1,m+1))
    for D in count(1):
        T=g.Transport(model.sat,D)
        if not force:
            try:z=fast.apply(T,path,W)*fac
            except g.Unforced:pass
            else:
                assert z.denominator==1
                return z.numerator%q
        x,t=one.specialization(T,W,B,q)
        assert t%q==0
        try:z=fast.apply(T,path,x)*fac
        except g.Unforced:continue
        assert z.denominator==1
        return z.numerator%q


class Window:
    def __init__(self,Q,p,a,backend="selected"):
        self.p=p;self.a=a;self.q=q=p**a
        self.backend=backend
        self.d=d=len(next(iter(Q)))
        self.zero=zero=(0,)*d
        self.Q=Q={v:w%q for v,w in Q.items() if w%q}
        assert Q.get(zero)==1
        self.D=D=max(map(sum,Q))
        self.L=L=2*a
        self.c=c=(L+p-1)//p
        self.limit=L*D
        self.small=tuple(v for v in product(range(self.limit+1),repeat=d)
                         if sum(v)<=self.limit)
        self.P={0:{zero:1}}
        self.model=one.Compact(sat.Saturate(tuple(v+(1,) for v in Q))) if backend=="selected" else None
        self.W=tuple(Q.values())
        self.cache={}
        # Pre-sum signed binomial factors for identical s.
        self.term=[sum((-1)**(j-s+j)*comb(c+j-1,j)*comb(j,s)
                       for j in range(s,a))%q for s in range(a)]

    def power(self,m):
        if m not in self.P:
            for j in range(max(self.P)+1,m+1):
                self.P[j]=poly_mul(self.P[j-1],self.Q,self.q)
        return self.P[m]

    def coeff(self,m,gamma):
        if min(gamma,default=0)<0 or sum(gamma)>m*self.D:return 0
        if not m:return int(gamma==self.zero)
        if self.backend=="harvey":
            key=m,gamma
            if key not in self.cache:
                self.cache[key]=import_module("harvey-selected").selected(tuple(self.Q.items()),gamma,m,self.p,self.a)
            return self.cache[key]
        if self.model is None:
            return self.power(m).get(gamma,0)
        key=m,gamma
        if key not in self.cache:
            self.cache[key]=integral_power_coeff(self.model,gamma+(m,),self.W,self.q)
        return self.cache[key]

    def section(self,P,r):
        out={}
        for s,h in enumerate(self.term):
            if not h:continue
            m=self.p*(self.c+s)-self.L
            cap=(self.c+s)*self.D
            V={}
            for v in self.small:
                if sum(v)>cap:continue
                target=tuple(self.p*i+j for i,j in zip(v,r))
                z=sum(w*self.coeff(m,sub(target,b)) for b,w in P.items())%self.q
                if z:V[v]=z
            B=poly_mul(V,self.power(self.L-self.c-s),self.q)
            for v,z in B.items():
                out[v]=(out.get(v,0)+h*z)%self.q
        assert not any(sum(v)>self.limit for v in out)
        return {v:z for v,z in out.items() if z}

    def inverse_coeff(self,b):
        P=self.power(self.L-1)
        while P and any(b):
            P=self.section(P,tuple(v%self.p for v in b))
            b=tuple(v//self.p for v in b)
        return P.get(self.zero,0)


def coefficient(P,Q,b,p,a,backend="selected"):
    if p<2 or a<1:raise ValueError("need a prime and positive precision")
    q=p**a; z=(0,)*len(b); u=pow(Q.get(z,0),-1,q)
    W=Window({x:v*u%q for x,v in Q.items()},p,a,backend)
    return sum(w*u*W.inverse_coeff(sub(b,gamma)) for gamma,w in P.items()
               if all(x>=y for x,y in zip(b,gamma)))%q


def replay():
    rng=random.Random(98444)
    tests=0
    for n in (1,2,3):
        z=(0,)*n
        terms=tuple(v for v in product(range(3),repeat=n) if 0<sum(v)<=2)
        for _ in range(36):
            p=rng.choice((2,3,5))
            a=rng.choice((1,2,3))
            if n==3:a=min(2,a)
            Q={v:rng.randint(-3,3) for v in rng.sample(terms,min(3,len(terms)))}
            P={v:rng.randint(-3,3) for v in rng.sample(terms,min(2,len(terms)))}
            Q[z]=1;P[z]=rng.randint(-3,3)
            b=tuple(rng.randrange(10) for _ in z)
            assert coefficient(P,Q,b,p,a,backend="dense")==int(rat.dynamic(P,Q,b))%(p**a)
            tests+=1
    M=one.Compact(sat.Saturate(((0,1),(1,1))))
    for p,a,m,k in ((2,3,5,2),(3,2,8,4),(5,2,7,3)):
        v=integral_power_coeff(M,(k,m),(2,3),p**a,force=True)
        assert v==comb(m,k)*2**(m-k)*3**k%(p**a)
    assert coefficient({(0,):1},{(0,):1,(1,):-2},(9,),3,2)==2**9%9
    assert coefficient({(0,):2},{(0,):3,(1,):-6},(5,),2,3,backend="dense")==0
    assert coefficient({(0,0):1},{(0,0):1,(1,0):-1,(0,1):-1},(4,3),2,3,
                       backend="dense")==35%8
    assert coefficient({(0,0):1},{(0,0):1,(1,0):-1,(0,1):-1},(4,3),2,2)==35%4
    # 1/(1+x) has alternating coefficients, even at a 200-bit index.
    assert coefficient({(0,):1},{(0,):1,(1,):1},(2**200+7,),2,4,
                       backend="dense")==15
    print(tests,"exact prime-power digit comparisons;",
          "3 forced scaled one-point powers, 2 end-to-end selected runs, and a 201-bit index")

if __name__=="__main__":
    replay()
