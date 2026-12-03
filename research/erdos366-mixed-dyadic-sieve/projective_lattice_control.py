#!/usr/bin/env python3
"""Exact projective-lattice finite controls; tiny modular roots by literal scan."""
from itertools import product
from math import gcd,isqrt
from random import Random
import sympy as S
T=S.symbols('t')
def mul(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def power(z,e):
    y=(1,0)
    for j in range(e): y=mul(y,z)
    return y
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def det(a,b): return a[0]*b[1]-a[1]*b[0]
def scale(a,d): return tuple(d*x for x in a)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def val(n,p):
    t=0
    while n%p==0:t+=1;n//=p
    return t
def local(K,e,p,a):
    v=val(e,p)
    h=min(a,2*v+1)
    out=set()
    for c in [0,1]:
        def z(r): return (r,1) if c==0 else (1,r)
        def F(r): return mul(K,power(z(r),e))[1]
        def Fp(r): return mul(K,mul(power(z(r),e-1),(e,0) if c==0 else (0,e)))[1]
        for r in range(p**h):
            if (c==1 and r%p!=0) or (1+r*r)%p==0 or F(r)%p**h:continue
            if a<=h:
                out.add((c,r,p**a));continue
            assert Fp(r)%p**v==0 and Fp(r)%p**(v+1)!=0
            for s in range(v+1,a-v):
                assert F(r)%p**(s+v)==0
                d=-(F(r)//p**(s+v))*pow((Fp(r)//p**v)%p,-1,p)%p
                r+=d*p**s
            assert F(r)%p**a==0
            out.add((c,r%p**(a-v),p**(a-v)))
    return sorted(out)
def saturate(basis,row):
    a,b=basis
    c,r,m=row
    L=lambda z: z[c]-r*z[1-c]
    u,v=L(a)%m,L(b)%m
    if gcd(u,m)!=1:a,b,u,v=b,a,v,u
    assert gcd(u,m)==1
    return scale(a,m),add(b,scale(a,-(v*pow(u,-1,m)%m)))
def gauss(a,b):
    while True:
        if dot(a,a)>dot(b,b):a,b=b,a
        d=(2*dot(a,b)+dot(a,a))//(2*dot(a,a))
        if not d:return a,b
        c=add(b,scale(a,-d))
        if dot(c,c)>=dot(a,a): return a,c
        b=c
def latt(K,e,D,R):
    if gcd(dot(K,K),D)!=1:return set()
    out=set()
    for rows in product(*(local(K,e,int(p),int(a)) for p,a in S.factorint(D).items())):
        a,b=(1,0),(0,1)
        for row in rows:a,b=saturate((a,b),row)
        a,b=gauss(a,b)
        M=abs(det(a,b))
        assert D<=e*M and 3*dot(a,a)**2<=4*M*M
        B=2*R*(isqrt(dot(a,a))+1)//M
        for j in range(-B,B+1):
            xy=add(scale(b,j),scale(a,T))
            f=S.Poly(mul(K,power(xy,e))[1]-D,T)
            assert not f.is_zero
            for k in f.ground_roots():
                if not k.is_Integer:continue
                z=add(scale(b,j),scale(a,int(k)))
                if max(map(abs,z))<=R and gcd(dot(z,z),D)==1:out.add(z)
    return out
def literal(K,e,D,R):
    return {z for z in product(range(-R,R+1),repeat=2)
       if mul(K,power(z,e))[1]==D and gcd(dot(K,K)*dot(z,z),D)==1}
def run():
    nr=0
    for e in [3,4,5]:
       for p in (2,3,5,7,11):
        for a in range(1,8 if p==2 else 5 if p<=5 else 3):
         P=p**a
         for K in [(1,0),(0,1),(2,1),(3,2),(4,3),(-1,4)]:
          if gcd(dot(K,K),p)!=1:continue
          L=local(K,e,p,a)
          for c in (0,1):
           for r in range(P):
            if (c==1 and r%p!=0) or (1+r*r)%p==0:continue
            z=(r,1) if c==0 else (1,r)
            b=mul(K,power(z,e))[1]%P==0
            assert b==any(c==C and (r-s)%M==0 for C,s,M in L), (K,e,p,a,c,r,L)
            nr+=1
    rng=Random(366)
    n=planted=0
    for e in [3,4,5]:
      for _ in range(72):
       K=tuple(rng.randrange(-15,16) for j in range(2))
       if e==4 and n%3:K=(1,0)
       z=tuple(rng.randrange(-12,13) for j in range(2))
       D=mul(K,power(z,e))[1]
       if D<0:K=scale(K,-1);D=-D
       if not D or gcd(dot(K,K)*dot(z,z),D)!=1:
           D=rng.randrange(1,2300)
       else:planted+=1
       assert latt(K,e,D,13)==literal(K,e,D,13),(K,e,D)
       n+=1
    print('projective residues',nr,'complete bounded rows',n,'planted',planted)
def full_controls():
    from nonprimitive_shift import full_search
    from variable_shift_control import cubefull
    def row(K,e,D,Q):
        return {z for z in latt(K,e,D,Q) if 1<=z[1]<=Q and abs(z[0])<=z[1]},0
    cases=[(1,500),(2,200),(4,200),(5,400),(6,600),(8,1000),
           (9,900),(10,2000),(12,1800),(13,3000),(20,3300),
           (24,5000),(26,6000),(30,10000),(34,16000),(60,22000),
           (1558,3570125),(2318,10440125)]
    rng=Random(2805)
    cases.extend((D,D*D+rng.randrange(1,120000)) for D in
                 [rng.randrange(1,130) for _ in range(14)])
    for D,X in cases:
        result,_=full_search(D,X,row)
        ref=next((t for t in range(1,isqrt(X-D*D)+1) if cubefull(t*t+D*D)),None)
        assert result==ref,(D,X,result,ref)
    print('complete all-gcd searches',len(cases),'nonprimitive t=2 verified at D=2,X=200')
if __name__=='__main__':
    run()
    full_controls()

