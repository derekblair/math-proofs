#!/usr/bin/env python3
from math import isqrt, prod

def prime(p):
    return p>1 and all(p%d for d in range(2,isqrt(p)+1))

def ring(r,mod=None):
    one=(1,)+(0,)*(r-2)
    def reduce(a):
        v=a[-1]
        return tuple((u-v) if mod is None else (u-v)%mod for u in a[:-1])
    def mul(a,b):
        c=[0]*r
        for i,x in enumerate(a):
            if not x:continue
            for j,y in enumerate(b):
                if y:c[(i+j)%r]+=x*y
        return reduce(c)
    def root(a):
        z=[0]*r;z[a%r]=1
        return reduce(z)
    def sub(a,b):
        return tuple((x-y) if mod is None else (x-y)%mod for x,y in zip(a,b))
    def powers(a,n):
        z=one
        while n:
            if n&1:z=mul(z,a)
            n//=2
            if n:a=mul(a,a)
        return z
    return one,mul,root,sub,powers

def embed(n,one):
    return (n,)+one[1:]

norms=local=0
for r in (5,13,17,29,37,41,53):
    S={a*a%r for a in range(1,r)}
    T=set(range(1,r))-S
    one,mul,root,sub,_=ring(r)
    def factor(U):
        g=one
        for a in sorted(U):g=mul(g,sub(root(a),one))
        return g
    G,Gp=factor(S),factor(T)
    assert G!=Gp and mul(G,Gp)==embed(r,one)
    Q=[q for q in range(3,300,2) if prime(q) and q!=r and len({pow(q,j,r) for j in range(r-1)})==r-1]
    for q in Q[:2]:
        one,mul,root,sub,powp=ring(r,q)
        g=tuple(v%q for v in G);gp=tuple(v%q for v in Gp)
        u=sub(root(1),one);H=q**(r-1)-1
        assert powp(u,H//(q*q-1))==g
        assert powp(g,q)==gp
        assert powp(u,H//(q-1))==embed(r%q,one)
        assert g!=tuple(0 for _ in g) and mul(g,gp)==embed(r%q,one)
        norms+=4
        for e in (1,2):
            m=q**e+2*H
            assert m%r==pow(q,e,r) and m%2
            pows=powp(u,q*m)
            assert pows==sub(root(q*m),one)
            t=3
            a,c=(5+e,9+2*e)
            b,d=q-a*t,m-c*t
            for eps in (-1,1):
                D=c*(eps-b)+a*d-a*eps**e
                assert (a*(m-eps**e)-D)%(q-eps)==0
                if eps==1:assert pow(r,abs(D),q)==1
                else:assert powp(g,abs(D))==powp(gp,abs(D))
            local+=1
print(f'{norms} exact local norm controls and {local} nonvacuous full cyclotomic controls')
