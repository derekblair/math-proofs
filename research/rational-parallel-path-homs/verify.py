from itertools import product
from random import Random
from math import prod

def grouped(F, w, q=None):
    # F[path][vertex][rank], w[vertex]. Literal rectangular product layout.
    p=len(F); half=p//2
    R=[range(len(A[0])) for A in F]
    left=list(product(*R[:half])); right=list(product(*R[half:]))
    X=[[prod(F[k][i][a] for k,a in enumerate(I)) for I in left] for i in range(len(w))]
    Y=[[prod(F[k+half][i][a] for k,a in enumerate(J)) for J in right] for i in range(len(w))]
    if q is None:q=max(1,len(w))
    M=[[0]*len(right) for _ in left]
    for row in range(0,len(w),q):
        for l in range(0,len(left),q):
            for r in range(0,len(right),q):
                for a in range(l,min(l+q,len(left))):
                    for b in range(r,min(r+q,len(right))):
                        M[a][b]+=sum(X[i][a]*w[i]*Y[i][b] for i in range(row,min(row+q,len(w))))
    return M

def dot(X,Y):
    return sum(a*b for rx,ry in zip(X,Y) for a,b in zip(rx,ry))

def mat(A,B):
    return [[sum(a*b for a,b in zip(x,y)) for y in zip(*B)] for x in A]

def partition(A,K,tail,head,lo,hi):
    if hi-lo==1:return tail[lo]*head[lo]*prod(B[lo][lo] for B in K)
    mid=(lo+hi)//2
    def term(X,Y):
        # Give the orientation arbitrary exact rank factors K[X,Y]·I.
        U=[[[B[i][j] for j in Y] for i in X] for B in K]
        V=[[[int(i==j) for j in Y] for i in Y] for B in K]
        return dot(grouped(U,[tail[i] for i in X],2),grouped(V,[head[i] for i in Y],2))
    X=list(range(lo,mid));Y=list(range(mid,hi))
    return term(X,Y)+term(Y,X)+partition(A,K,tail,head,lo,mid)+partition(A,K,tail,head,mid,hi)

rng=Random(834571)
for j in range(180):
    p=rng.randrange(3,7); n,m=rng.randrange(1,6),rng.randrange(1,6)
    lens=[rng.randrange(1,4) if p<=4 else rng.randrange(1,3) for _ in range(p)]
    U=[[[rng.randrange(-2,3) for _ in range(l)] for _ in range(n)] for l in lens]
    V=[[[rng.randrange(-2,3) for _ in range(l)] for _ in range(m)] for l in lens]
    w=[rng.randrange(-2,3) for _ in range(n)];z=[rng.randrange(-2,3) for _ in range(m)]
    X=[mat(a,list(zip(*b))) for a,b in zip(U,V)]
    truth=sum(w[i]*z[j]*prod(K[i][j] for K in X) for i in range(n) for j in range(m))
    assert dot(grouped(U,w,2),grouped(V,z,3)) == truth
print('PASS 180 signed rectangular cut coefficients')

for j in range(36):
    n=rng.randrange(2,5); p=3+j%2
    A=[[0]*n for _ in range(n)]
    for i in range(n):
        for k in range(i):A[i][k]=A[k][i]=rng.randrange(2)
    idx=2; E=[]; K=[]
    W=[[rng.randrange(-2,3) for _ in range(n)] for _ in range(2)]
    for t in range(p):
        # All paths have at least two edges, internal vertices pairwise distinct.
        seq=[0,idx]; idx+=1; W.append([rng.randrange(-2,3) for _ in range(n)])
        if t==0 and j%3==0:
            seq.append(idx);idx+=1;W.append([rng.randrange(-2,3) for _ in range(n)])
        E.extend(zip(seq,seq[1:]+[1]))
        B=A
        for k in seq[1:]:B=mat([[x*y for x,y in zip(row,W[k])] for row in B],A)
        K.append(B)
    truth=sum(prod(W[i][v] for i,v in enumerate(f)) for f in product(range(n),repeat=idx)
              if all(A[f[i]][f[k]] for i,k in E))
    assert partition(A,K,W[0],W[1],0,n)==truth
print('PASS 36 literal signed weighted parallel-path homomorphism counts')
