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

def resultant_pp(n,l,F):
    j=n//l;d=n-j;C=[]
    for i in range(d):
        row=[0]*n
        for k,v in enumerate(F):row[(i+k)%n]+=v
        for k in range(n-1,d-1,-1):
            x=row[k]
            for t in range(l):row[k-d+t*j]-=x
        C.append(row[:d])
    return det(C)

def value(F,q):
    x=0
    for v in reversed(F):x=x*q+v
    return x

def shifted_polynomial(a, constants, slopes, e):
    # Each factor in the cleared numerator is C+a_j*(z-1).
    assert prod(constants)==a**len(constants)
    assert all(j>0 for j in slopes) and constants!=slopes
    v=[1]
    for C,b in zip(constants,slopes):
        out=[0]*(len(v)+1)
        for j,x in enumerate(v):out[j]+=(C-b)*x;out[j+1]+=b*x
        v=out
    while len(v)<=e:v.append(0)
    v[e]-=a**len(constants)
    return v

random=Random(568113)
resultant_controls=0
for n,l in ((5,5),(7,7),(8,2),(9,3),(11,11),(13,13),(16,2),(25,5)):
    for Cs in ([12,3],[-6,-6,6],[-12,-3,6],[6,6,6,6]):
        for e in range(10):
            Bs=[random.randrange(1,19) for _ in Cs]
            if Bs==Cs:Bs[0]+=1
            F=shifted_polynomial(6,Cs,Bs,e)
            D=resultant_pp(n,l,F);assert D
            for z in (2,3,5,9,29,87):
                assert D%gcd((z**n-1)//(z**(n//l)-1),value(F,z))==0
                resultant_controls+=1

norms=cyclic=0
for r,n,l in ((11,5,5),(17,8,2),(19,9,3),(23,11,11),(31,5,5),(37,9,3),
              (41,5,5),(61,5,5),(71,7,7),(97,16,2)):
    Q=[q for q in range(3,220,2) if prime(q) and q!=r and
       len({pow(q,j,r) for j in range(r-1)})==r-1]
    for q in Q[:2]:
        subgroup={pow(q,n*j,r) for j in range((r-1)//n)}
        assert r-1 in subgroup
        one,mul,root,sub,powp=ring(r,q)
        H=q**(r-1)-1;u=sub(root(1),one)
        g=one;gp=one
        for a in sorted(subgroup):
            g=mul(g,sub(root(a),one))
            gp=mul(gp,sub(root(pow(q,n//l,r)*a),one))
        L=(q**n-1)//(q**(n//l)-1)
        assert powp(u,H//(q**n-1))==g and powp(g,q**(n//l))==gp
        assert powp(g,q**n)==g and powp(g,q**(n//l)-1)!=tuple(0 for _ in g)
        beta=powp(g,q**(n//l)-1)
        assert powp(beta,L)==one and mul(g,beta)==gp
        norms+=6
        for e in (1,2):
            b1=next(z for z in range(3,400,2) if gcd(z,2*H)==1)
            b2=pow(q,e)*(pow(b1,-1,2*H))%(2*H)+2*H
            m=b1*b2
            assert powp(u,q*m)==sub(root(q*m),one)
            # q(t)=(q-1)t+1 and two synthetic factors with at t=0
            # both constants -1, i.e. both normalized slopes negative.
            a=q-1
            F=shifted_polynomial(a,[-a,-a],[b1+1,b2+1],e)
            assert value(F,q)==a*a*(m-q**e)
            D=resultant_pp(n,l,F);assert D and D%gcd(L,value(F,q))==0
            assert powp(beta,abs(D)%L)==one
            cyclic+=1
print(f'{resultant_controls} exact resultant controls, {norms} norm controls, {cyclic} nonvacuous cyclic checks')

def resultant6(F):
    # Phi_6(z)=z^2-z+1, and conjugate sum/product of z are both 1.
    a,b=0,0
    for v in reversed(F):a,b=v-b,a+b
    return a*a+a*b+b*b

degree13=0
one,mul,root,sub,powp=ring(13)
def gamma(a):return sub(embed(2,one),tuple(x+y for x,y in zip(root(a),root(-a))))
for s,C in ((2,-1),(6,-3),(7,-3),(11,-1)):
    num=mul(gamma(s**3),gamma(s**4));den=mul(gamma(1),gamma(s))
    assert sub(num,den)[0]==C
    q=next(p for p in range(3,300,2) if p%13==s and prime(p))
    oneq,mulq,rootq,subq,powq=ring(13,q)
    u=subq(rootq(1),oneq)
    g=tuple(x%q for x in gamma(1))
    B=powq(g,(q**6-1)//(q*q-q+1))
    qnum=tuple(x%q for x in num);qden=tuple(x%q for x in den)
    assert mulq(B,qden)==qnum and powq(B,q*q-q+1)==oneq
    for e in range(12):
        Fs=[shifted_polynomial(6,[-6,-6],[q-1,2*q],e),
            shifted_polynomial(6,[12,3],[3,q],e)]
        for F in Fs:
            D3,D6=resultant_pp(3,3,F),resultant6(F)
            assert D3 or D6
            v=value(F,q)
            assert D3%gcd(q*q+q+1,v)==0
            assert D6%gcd(q*q-q+1,v)==0
            degree13+=1
print(f'{degree13} exact degree-13 paired resultant controls (all four primitive residue classes)')
