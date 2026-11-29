from itertools import product
from fractions import Fraction
from random import Random
from math import prod
from dataclasses import dataclass
from copy import deepcopy

def trans(A): return list(map(list,zip(*A)))
def mat(A,B,p): return [[sum(x*y for x,y in zip(a,b))%p for b in trans(B)] for a in A]
def add(A,B,p): return [[(x+y)%p for x,y in zip(a,b)] for a,b in zip(A,B)]
def zeros(n,m):return [[0]*m for _ in range(n)]
def rankids(A,p=None):
    a=[list(map(Fraction,r)) if p is None else [x%p for x in r] for r in A]
    n=len(a); piv=[]; ix=list(range(n)); j=0
    for k in range(len(a[0]) if n else 0):
        u=next((i for i in range(j,n) if a[i][k]),None)
        if u is None:continue
        a[j],a[u]=a[u],a[j]; ix[j],ix[u]=ix[u],ix[j]; piv.append(ix[j]); 
        inv=1/a[j][k] if p is None else pow(a[j][k],-1,p)
        for i in range(j+1,n):
            z=a[i][k]*inv; a[i]=[x-z*y for x,y in zip(a[i],a[j])]
            if p is not None:a[i]=[x%p for x in a[i]]
        j+=1
        if j==n:break
    return piv

def inv(A,p):
    d=len(A); T=[[x%p for x in a]+[int(i==j) for j in range(d)] for i,a in enumerate(A)]
    for j in range(d):
        i=next(i for i in range(j,d) if T[i][j]); T[j],T[i]=T[i],T[j]
        z=pow(T[j][j],-1,p);T[j]=[w*z%p for w in T[j]]
        for i in range(d):
            if i!=j:
                z=T[i][j];T[i]=[(u-z*v)%p for u,v in zip(T[i],T[j])]
    return [a[d:] for a in T]
def gram(A,B):
    return [[sum(x*y for x,y in zip(a,b)) for b in B] for a in A]
def det(A):
    A=[list(map(Fraction,r)) for r in A]; z=1
    for j in range(len(A)):
        i=next((i for i in range(j,len(A)) if A[i][j]),None)
        if i is None:return 0
        if i!=j:A[i],A[j]=A[j],A[i];z=-z
        z*=A[j][j]
        for i in range(j+1,len(A)):
            s=A[i][j]/A[j][j]; A[i]=[u-s*v for u,v in zip(A[i],A[j])]
    assert z==int(z)
    return int(z)
PR=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109]

def basis(A):
    if len(A)==1:return A if any(A[0]) else []
    h=len(A)//2
    u=basis(A[:h])+basis(A[h:])
    G=gram(u,u)
    k=len(rankids(G)) # independent rational oracle standing in for certified LV rank.
    for p in PR:
        inds=rankids(G,p)
        if len(inds)==k:return [u[i] for i in inds]
    raise AssertionError("extend test prime pool")

def compact(A):
    u=basis(A);h=gram(u,u)
    return u,h,gram(A,u),det(h)

def factor(C,p):
    u,h,z,d=C
    assert d%p
    return (mat(z,inv(h,p),p),u) if u else ([[] for _ in z],u)

@dataclass
class H:
    n:int
    d:object=None
    L:object=None
    R:object=None
    LR:object=None
    RL:object=None

def cut(A,l,r):
    return [a[list(r)[0]:list(r)[-1]+1] for a in A[list(l)[0]:list(l)[-1]+1]]
def from_dense(A,t,p):
    s=len(A)
    if s<=t:return H(s,deepcopy(A))
    k=s//2; l=range(k); r=range(k,s)
    X=cut(A,l,r);Y=cut(A,r,l)
    f=lambda T,r: ([(list(x),list(y)) for x,y in zip(trans(T[0]),T[1])] if T[1] else [])
    return H(s,None,from_dense(cut(A,l,l),t,p),from_dense(cut(A,r,r),t,p),
         f(factor(compact(X),p),r),f(factor(compact(Y),p),l))
def skinny(A,X,p,tr=False):
    if A.d is not None:return mat(trans(A.d) if tr else A.d,X,p)
    k=A.L.n
    L=skinny(A.L,X[:k],p,tr);R=skinny(A.R,X[k:],p,tr)
    a,b=([(v,u) for u,v in A.RL],[(v,u) for u,v in A.LR]) if tr else (A.LR,A.RL)
    def extra(d,F,X):
        if not F:return d
        return add(d,mat(trans([u for u,v in F]),mat([v for u,v in F],X,p),p),p)
    return extra(L,a,X[k:])+extra(R,b,X[:k])

def add_rank(A,F,p):
    if not F:return
    if A.d is not None:
        A.d=add(A.d,mat(trans([u for u,v in F]),[v for u,v in F],p),p)
        return
    k=A.L.n
    A.LR+= [(u[:k],v[k:]) for u,v in F];A.RL+= [(u[k:],v[:k]) for u,v in F]
    add_rank(A.L,[(u[:k],v[:k]) for u,v in F],p)
    add_rank(A.R,[(u[k:],v[k:]) for u,v in F],p)

def mul(A,B,p):
    s=A.n
    if A.d is not None:return H(s,mat(A.d,B.d,p))
    L,R=mul(A.L,B.L,p),mul(A.R,B.R,p)
    def block(X,Y,F,G):
        lhs=list(zip(trans(skinny(X,trans([u for u,v in G]),p)),[v for u,v in G])) if G else []
        rhs=list(zip([u for u,v in F],trans(skinny(Y,trans([v for u,v in F]),p,True)))) if F else []
        return lhs+rhs
    def corr(F,G):
        if not F or not G:return []
        J=mat([v for u,v in F],trans([u for u,v in G]),p)
        return list(zip([u for u,v in F],mat(J,[v for u,v in G],p)))
    add_rank(L,corr(A.LR,B.RL),p);add_rank(R,corr(A.RL,B.LR),p)
    return H(s,None,L,R,block(A.L,B.R,A.LR,B.LR),block(A.R,B.L,A.RL,B.RL))

def diag(A):
    if A.d is not None:return [a[i] for i,a in enumerate(A.d)]
    return diag(A.L)+diag(A.R)

def I(n):return [[int(i==j) for j in range(n)] for i in range(n)]

rng=Random(41278)
for t in range(220):
    n,m=rng.randrange(1,12),rng.randrange(1,12)
    A=[[rng.randrange(2) for j in range(m)] for i in range(n)]
    C=compact(A)
    assert len(C[0])==len(rankids(A))
    for p in PR[:8]:
        if C[-1]%p and C[0]:
            u,v=factor(C,p)
            assert mat(u,v,p)==A
print('PASS 220 certified Gram layouts, valid-prime factors, no integer adjugate')
A=[[1,1,0],[1,0,1]]
C=compact(A)
assert C[-1]==3 and len(rankids(C[1],3))==1 and len(rankids(A,3))==2
assert mat(*factor(C,5),5)==A
print('PASS odd-characteristic isotropy control')

for t in range(96):
    n=rng.randrange(2,13); d=rng.randrange(1,n+1);p=1000000007
    A=[[rng.randrange(-3,4) for _ in range(n)] for _ in range(n)]
    B=[[rng.randrange(-3,4) for _ in range(n)] for _ in range(n)]
    H1=from_dense(A,d,p);H2=from_dense(B,d,p)
    # Raw signed leaves remain valid mod p without rational coefficients.
    U=mul(H1,H2,p)
    Q=mat(A,B,p)
    assert skinny(U,I(n),p)==Q and skinny(U,I(n),p,True)==trans(Q)
    assert diag(U)==[a[i] for i,a in enumerate(Q)]
print('PASS 96 complete nonsymmetric coarsened hierarchy products and transposes')

C=[[0,1,1],[1,0,1],[1,1,0]]
for t in range(32):
    n=rng.randrange(1,6);d=rng.randrange(1,n+1);p=1000000007
    T=zeros(n,n)
    for i in range(n):
        for j in range(i):T[i][j]=T[j][i]=rng.randrange(2)
    W=[[rng.randrange(-3,4) for i in range(n)] for _ in range(5)]
    def dg(a):return [[v*int(i==j) for j in range(n)] for i,v in enumerate(a)]
    A=from_dense(T,d,p)
    X=diag(mul(mul(mul(mul(A,from_dense(dg(W[1]),d,p),p),A,p),from_dense(dg(W[2]),d,p),p),A,p))
    Y=diag(mul(mul(mul(mul(A,from_dense(dg(W[3]),d,p),p),A,p),from_dense(dg(W[4]),d,p),p),A,p))
    edges=[(0,1),(0,2),(1,2),(0,3),(0,4),(3,4)]
    Z=sum(prod(W[i][v] for i,v in enumerate(f)) for f in product(range(n),repeat=5) if all(T[f[u]][f[v]] for u,v in edges))
    assert sum(a*b*c for a,b,c in zip(W[0],X,Y))%p==Z%p
print('PASS 32 literal signed concatenated cactus counts under coarsened products')

def had(A,B,p):
    if A.d is not None:return H(A.n,[[x*y%p for x,y in zip(a,b)] for a,b in zip(A.d,B.d)])
    def F(X,Y):
        return [([a*b%p for a,b in zip(u,s)],[a*b%p for a,b in zip(v,t)]) for (u,v),(s,t) in product(X,Y)]
    return H(A.n,None,had(A.L,B.L,p),had(A.R,B.R,p),F(A.LR,B.LR),F(A.RL,B.RL))

def frob(A,B,z,w,p):
    if A.d is not None:
        return sum(z[i]*w[j]*A.d[i][j]*B.d[i][j] for i,j in product(range(A.n),repeat=2))%p
    k=A.L.n;z0,z1=z[:k],z[k:];w0,w1=w[:k],w[k:]
    def part(F,G,z,w):
        return sum(sum(a*b*d for a,b,d in zip(u,s,z))*sum(a*b*d for a,b,d in zip(v,t,w))
                   for (u,v),(s,t) in product(F,G))%p
    return (frob(A.L,B.L,z0,w0,p)+frob(A.R,B.R,z1,w1,p)+
      part(A.LR,B.LR,z0,w1)+part(A.RL,B.RL,z1,w0))%p

for t in range(64):
    n=rng.randrange(2,11);d=rng.randrange(1,n+1);p=1000000007
    A=[[rng.randrange(-3,4) for _ in range(n)] for _ in range(n)]
    B=[[rng.randrange(-3,4) for _ in range(n)] for _ in range(n)]
    X,Y=from_dense(A,d,p),from_dense(B,d,p)
    assert skinny(had(X,Y,p),I(n),p)==[[a*b%p for a,b in zip(u,v)] for u,v in zip(A,B)]
    z,w=[[rng.randrange(-3,4) for _ in range(n)] for _ in range(2)]
    assert frob(X,Y,z,w,p)==sum(z[i]*w[j]*A[i][j]*B[i][j] for i,j in product(range(n),repeat=2))%p
print('PASS 64 signed nonsymmetric Hadamard + root Frobenius closures')

for t in range(16):
    n=rng.randrange(2,4);d=rng.randrange(1,n+1);p=1000000007
    G=zeros(n,n)
    for i in range(n):
        for j in range(i):G[i][j]=G[j][i]=rng.randrange(2)
    W=[[rng.randrange(-2,3) for i in range(n)] for _ in range(9)]
    def D(u):return from_dense([[W[u][i]*int(i==j) for j in range(n)] for i in range(n)],d,p)
    A=from_dense(G,d,p)
    def arm(u):return mul(mul(A,D(u),p),A,p)
    X,Y,Z=[had(arm(i),arm(i+1),p) for i in (3,5,7)]
    got=frob(mul(mul(X,D(1),p),Y,p),Z,W[0],W[2],p)
    E=[]
    for u,v,s in [(0,1,3),(1,2,5),(0,2,7)]:
        E.extend([(u,s),(u,s+1),(v,s),(v,s+1)])
    expect=sum(prod(W[i][v] for i,v in enumerate(f)) for f in product(range(n),repeat=9)
               if all(G[f[x]][f[y]] for x,y in E))
    assert got==expect%p
print('PASS 16 signed literal 2-connected three-bundle necklace hom counts')
