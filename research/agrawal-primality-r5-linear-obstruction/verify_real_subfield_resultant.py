#!/usr/bin/env python3
from math import gcd,isqrt,prod
from random import Random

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

def det(A):
    # Fraction-free Bareiss elimination.
    A=[a[:] for a in A];N=len(A);prev=sign=1
    for k in range(N-1):
        if not A[k][k]:
            p=next((i for i in range(k+1,N) if A[i][k]),None)
            if p is None:return 0
            A[k],A[p]=A[p],A[k];sign=-sign
        x=A[k][k]
        for i in range(k+1,N):
            for j in range(k+1,N):
                num=A[i][j]*x-A[i][k]*A[k][j]
                assert num%prev==0
                A[i][j]=num//prev
        for i in range(k+1,N):A[i][k]=0
        prev=x
    return sign*A[-1][-1]

def row_poly(a,others,e):
    v=[1]
    for b in others:
        p=[0]*(len(v)+1)
        for i,x in enumerate(v):p[i]+=(a-b)*x;p[i+1]+=b*x
        v=p
    while len(v)<=e:v.append(0)
    v[e]-=a**len(others)
    return v

def resultant(d,F):
    # Matrix of multiplication by F modulo 1+z+...+z^(d-1).
    C=[]
    for i in range(d-1):
        row=[0]*d
        for j,v in enumerate(F):row[(i+j)%d]+=v
        C.append([v-row[-1] for v in row[:-1]])
    return det(C)

def value(F,q):
    x=0
    for v in reversed(F):x=x*q+v
    return x

random=Random(2565133)
results=0
for d in range(2,17):
    for i in range(12):
        a=random.randrange(1,9)
        if i%2 and a>1:
            o=[random.randrange(1,a)] # primitive factor has larger slope
        else:
            o=[a+random.randrange(1,9)]+[a+random.randrange(9) for _ in range(i%4)]
        F=row_poly(a,o,random.randrange(2*d))
        D=resultant(d,F);assert D
        for q in (2,3,4,7,11,41):
            Sd=(q**d-1)//(q-1)
            assert D%gcd(Sd,value(F,q))==0
            results+=1

norms=full=0
for r in (5,7,11,13,17,19,23,29,31,37,41):
    d=(r-1)//2
    Q=[q for q in range(3,220,2) if prime(q) and q!=r and
       len({pow(q,j,r) for j in range(r-1)})==r-1]
    for q in Q[:2]:
        one,mul,root,sub,powp=ring(r,q)
        u=sub(root(1),one);H=q**(r-1)-1
        g=mul(u,sub(root(-1),one))
        gp=mul(sub(root(q),one),sub(root(-q),one))
        assert g==powp(u,1+q**d) and gp==powp(g,q)
        assert powp(g,q**d)==g
        assert powp(u,H//(q-1))==embed(r%q,one)
        b=powp(g,q-1);Sd=(q**d-1)//(q-1)
        assert mul(b,g)==gp and powp(b,Sd)==one
        norms+=6
        for e in (1,2):
            m=q**e+2*H
            assert powp(u,q*m)==sub(root(q*m),one)
            a=q-1
            F=row_poly(a,[m-1],e)
            assert value(F,q)==a*(m-q**e)
            D=resultant(d,F);assert D and D%gcd(Sd,value(F,q))==0
            assert powp(b,abs(D)%Sd)==one
            full+=1
print(f'{results} exact resultant divisibility controls; {norms} norm controls; {full} nonvacuous cyclic controls')
