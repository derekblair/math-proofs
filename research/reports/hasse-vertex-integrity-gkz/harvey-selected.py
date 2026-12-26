#!/usr/bin/env python3
"""Harvey (2015), Theorem 4.1, with the coefficient center chosen directly."""
from importlib import import_module as I
from functools import lru_cache
from math import prod
ff=I("matrix-factorial")


@lru_cache(None)
def comps(m,n):
    if n==1:return ((m,),)
    return tuple((i,)+a for i in range(m+1) for a in comps(m-i,n-1))


def valfact(n,p):
    r=0
    while n:
        n//=p
        r+=n
    return r


def scale_down(a,b,p,k):
    v=0
    while b%p==0:
        assert b
        b//=p;v+=1
    assert a%p**v==0
    return a//p**v*pow(b,-1,p**k)%p**k


def fact(n,q):
    return ff.accelerated([[(0,1)]],1,n,q)[0][0]


def selected(F,x,n,p,k=1,*,accelerated=None):
    """Nonnegative n and residue modulo p**k (prime p, k>=1)."""
    if any(i<0 for i in x):return 0
    if n==0:return int(not any(x))
    if not F:return 0
    for i,a in enumerate(x):
        if a>n*max(t[i] for t,w in F):return 0
    d=max(1,max(sum(y) for y,w in F))
    if d%p==0:d+=1
    N=len(x)+1
    h=N*(d-1)+1
    b=x+(n*d-sum(x),)
    if b[-1]<0:return 0
    F=tuple((y+(d-sum(y),),w) for y,w in F)
    W=comps(h,N)
    index={a:i for i,a in enumerate(W)}
    w=W[0]; center=tuple(i+j for i,j in zip(b,w))
    v=valfact(n,p)
    r=p**(k+v)
    R=r*p**v
    nf=fact(n,R)
    V=[]
    for t in W:
        u=tuple(a-j for a,j in zip(center,t))
        if any(a<0 or a%d for a in u):V.append(0)
        else:V.append(scale_down(nf,prod(fact(a//d,R) for a in u)%R,p,k+v))
    M=[]
    for t in W:
        i=next(i for i,a in enumerate(t) if a>=d)
        s=tuple(a-d*int(i==j) for j,a in enumerate(t))
        A=[(0,)]*len(W)
        for y,a in F:
            z=index[tuple(s0+y0 for s0,y0 in zip(s,y))]
            A[z]=((center[i]-s[i]-y[i])*a,-y[i]*a)
        M.append(A)
    if accelerated is None:accelerated=n>32
    if accelerated:
        P=ff.accelerated(M,0,n,r)
        a=sum(t*z for t,z in zip(P[0],V))%r
    else:
        S=[[(j,c[0],c[1]) for j,c in enumerate(row) if len(c)==2] for row in M]
        for x in range(n):
            V=[sum((u+x*v)*V[j] for j,u,v in row)%r for row in S]
        a=V[0]
    return scale_down(a,pow(d,n,r)*nf%r,p,k)


def joint_digit(factors,b,m,p,k=1,**options):
    """Group powers, extracting one coefficient of a single Cayley sum."""
    F=tuple((a+tuple(int(i==j) for i in range(len(m))),w)
             for j,G in enumerate(factors) for a,w in G)
    n=sum(m)
    s=valfact(n,p)-sum(valfact(i,p) for i in m)
    q=p**(k+s+valfact(n,p))
    den=scale_down(fact(n,q),prod(fact(l,q) for l in m)%q,p,k+s)
    return scale_down(selected(F,b+m,n,p,k+s,**options),den,p,k)


def replay():
    from itertools import product
    from random import Random
    L=I("lucas-cayley").literal
    rng=Random(41)
    checks=0
    for p in (2,3,5,7):
        for k in (1,2,3):
            for F in ((((0,),1),((1,),2),((2,),1)),
                      (((0,0),1),((1,0),1),((0,1),2),((1,1),3)),
                      (((0,0),1),((1,0),2),((0,1),1))):
                n=p+rng.randrange(p+1)
                q=p**k
                tab=L((F,),(n,),q)
                for r in range(6):
                    b=tuple(rng.randrange(2*n+1) for _ in F[0][0])
                    assert selected(F,b,n,p,k,accelerated=False)==tab.get(b,0),(p,k,n,b)
                    checks+=1
    fast=0
    for p in (3,5,7,11,29):
        F=(((0,),1),((1,),2),((2,),1))
        n=p+1
        tab=L((F,),(n,),p**2)
        for b in ((0,),(n-1,),(n,),(2*n,)):
            assert selected(F,b,n,p,2,accelerated=True)==tab.get(b,0)
            fast+=1
    grouped=0
    for p in (2,3,5,7):
        F=((((0,),1),((1,),1)),(((0,),1),((1,),1)))
        n=(p-1,p-1)
        tab=L(F,n,p**2)
        for b in range(2*p-1):
            assert joint_digit(F,(b,),n,p,2,accelerated=False)==tab.get((b,),0)
            grouped+=1
    abc=I("cartier-algebraic")
    H=I("prime-power-coefficients")
    from math import comb
    branch=I("singular-algebraic")
    alg=0
    for p in (2,3,5,7):
        E={(0,1):1,(1,0):-1,(0,2):-1}
        for j in (1,2,7,23,69):
            assert abc.extract(E,{},(0,),(j,),p,backend="harvey")==comb(2*(j-1),j-1)//j%p
            alg+=1
        if p!=2:
            E,_,fn=branch.fixture(-1,1,1)
            E={a:int(w) for a,w in E.items()}
            for b in ((2,0),(1,3),(2,5)):
                assert abc.extract(E,{(1,0):1},(1,0),b,p,backend="harvey")==abc.c.rat.mm(fn(b),p)
                alg+=1
    E={(0,1):1,(1,0):-1,(0,2):-1}
    assert abc.extract(E,{},(0,),(2**125,),2,backend="harvey")==1
    rational=0
    for p in (2,3,5):
        for a in (1,2,3):
            numerator={(0,0):1,(1,0):3}
            denom={(0,0):1,(1,0):-2,(0,1):-1}
            for b in ((2,3),(7,5)):
                z=H.coefficient(numerator,denom,b,p,a,backend="harvey")
                assert z==int(H.rat.dynamic(numerator,denom,b))%(p**a)
                rational+=1
    print(checks,"arbitrary homogeneous-center comparisons;",fast,
          "accelerated comparisons;",grouped,"grouped degree comparisons with factorial deflation;",
          alg,"algebraic coefficients and a 126-bit index;",rational,"rational prime-power coefficients")


if __name__=="__main__":replay()
