#!/usr/bin/env python3
"""Exact constructive examples, independently reconstructing edge spaces."""
from fractions import Fraction as Q
from random import Random
from itertools import combinations

def dot(x,y,p): return sum(a*b for a,b in zip(x,y))%p
def rr(A,n,p):
    A=[list(v) for v in A]; piv=[]; i=0
    for j in range(n):
        h=next((h for h in range(i,len(A)) if A[h][j]%p),None)
        if h is None:continue
        A[h],A[i]=A[i],A[h]; a=pow(A[i][j],-1,p);A[i]=[a*b%p for b in A[i]]
        for t in range(len(A)):
            if t==i:continue
            a=A[t][j]
            if a:A[t]=[(b-a*c)%p for b,c in zip(A[t],A[i])]
        piv.append(j);i+=1
    return A[:i],piv
def basis(A,n,p):return rr(A,n,p)[0]
def null(A,n,p):
    D,P=rr(A,n,p); result=[]
    for j in set(range(n))-set(P):
        u=[0]*n;u[j]=1
        for a,k in zip(D,P):u[k]=(-a[j])%p
        result.append(u)
    return result
def cap(A,B,n,p):
    return null(null(A,n,p)+null(B,n,p),n,p)
def size(A,n,p):return len(basis(A,n,p))
def pair(R,U,p):return [[dot(x,y,p) for y in U] for x in R]
def unit(i,n):return [int(j==i) for j in range(n)]
def add(x,y,a,p):return [(i+a*j)%p for i,j in zip(x,y)]
def linear(xs,coeff,n,p):
    return [sum(x[i]*a for x,a in zip(xs,coeff))%p for i in range(n)]
def nondeg(R,U,n,p):
    M=pair(R,U,p)
    _,C=rr(M,len(U),p)
    _,I=rr(list(zip(*[[row[j] for j in C] for row in M])),len(R),p)
    return [R[i] for i in I],[U[j] for j in C]

def test(n,copies,mode,p):
    rng=Random(100000*n+100*copies+p+len(mode))
    # Each edge picture contributes one coordinate to each endpoint
    # in both primal and dual lists. A path residual uses genuinely
    # distinct U lines with both neighboring off-diagonal blocks active.
    m=0; U=[[] for _ in range(n)]; R=[[] for _ in range(n)]
    def e(x,y):
        nonlocal m
        for z in {x,y}:
            U[z].append({m:1});R[z].append({m:1})
        m+=1
    for i in range(n):
        for _ in range(copies):e(i,(i+1)%n)
    if mode=='matching':
        for i in range(0,n-1,2):e(i,i+1)
        e(n-1,n-1)
    elif mode=='path':
        assert p>=3
        U[0].append({m:1}); R[0].append({m:1})
        U[1].append({m:1,m+1:1});R[1].append({m:2,m+1:p-1})
        U[2].append({m+1:1});R[2].append({m+1:1})
        m+=2
        for i in range(3,n,2):e(i,i+1)
    elif mode=='many-single':
        for i in range(n):
            e(i,i);e(i,i)
    U=[[[z.get(j,0) for j in range(m)] for z in V] for V in U]
    R=[[[z.get(j,0) for j in range(m)] for z in V] for V in R]
    d=len(U[0])
    # Ambient shear S and inverse dual shear (same pairing).
    for _ in range(4*m):
        i,j=rng.sample(range(m),2);a=rng.randrange(1,p)
        for UU,RR in zip(U,R):
            for u in UU:u[i]=(u[i]+a*u[j])%p
            for v in RR:v[j]=(v[j]-a*v[i])%p
    # Different vertex-local shears, in dual bases.
    if d>1:
        for UU,RR in zip(U,R):
            for _ in range(4*d):
                i,j=rng.sample(range(d),2);a=rng.randrange(1,p)
                UU[i]=add(UU[i],UU[j],a,p)
                RR[j]=add(RR[j],RR[i],-a,p)
    for i in range(n):
        for j in range(n):
            M=pair(R[i],U[j],p)
            if i==j:assert M==[unit(k,d) for k in range(d)]
            elif (i-j)%n not in (1,n-1):
                assert not any(map(any,M))
    r=size(sum(U,[]),m,p);assert r==m==size(sum(R,[]),m,p)
    eps=r-Q(n*d,2)
    W=[cap(U[i],U[(i+1)%n],m,p) for i in range(n)]
    V=[cap(R[i],R[(i+1)%n],m,p) for i in range(n)]
    S=[];E=[];F=[]
    for i in range(n):
        fi,ei=nondeg(V[i],W[i],m,p)
        s=len(fi);assert s==len(ei)==size(pair(fi,ei,p),s,p)
        assert s>=Q(d,2)-3*eps
        S.append(s);F.append(fi);E.append(ei)
    Es=sum(E,[]);Fs=sum(F,[])
    assert size(pair(Fs,Es,p),sum(S),p)==sum(S)
    Ua=null(Fs,m,p);Ra=null(Es,m,p)
    UP=[cap(u,Ua,m,p) for u in U];RP=[cap(v,Ra,m,p) for v in R]
    for i in range(n):
        rem=d-S[i-1]-S[i]
        assert 0<=rem<=6*eps and len(UP[i])==len(RP[i])==rem
        assert size(pair(RP[i],UP[i],p),rem,p)==rem
        assert size(U[i]+E[i-1]+E[i],m,p)==d
        assert size(R[i]+F[i-1]+F[i],m,p)==d
    rem_rank=r-sum(S)
    assert rem_rank<=(3*n+1)*eps
    assert size(sum(UP,[]),m,p)==size(sum(RP,[]),m,p)==rem_rank
    if mode=='exact':assert eps==0 and all(s==copies for s in S)

ncase=0
for n in (5,7,9):
    for p in (2,3,5):
        for q in (1,2,4):
            for op in ('exact','matching','many-single',*(() if p==2 else ('path',))):
                test(n,q,op,p);ncase+=1
print(f'PASS {ncase} finite-field constructions, exact and near-exact, including non-clique path residuals')
