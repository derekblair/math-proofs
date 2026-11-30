from fractions import Fraction as Q
from itertools import combinations
from random import Random

def rank(M):
    B=[list(map(Q,r)) for r in M]
    k=0
    for j in range(len(B[0])):
        u=next((u for u in range(k,len(B)) if B[u][j]),None)
        if u is None:continue
        B[k],B[u]=B[u],B[k]
        for i in range(k+1,len(B)):
            if B[i][j]:
                c=B[i][j]/B[k][j]
                for h in range(j,len(B[i])):B[i][h]-=c*B[k][h]
        k+=1
        if k==len(B):break
    return k

def matmul(A,D):
    n=len(A); P=[[0]*n for i in range(n)]
    for i,L in enumerate(A):
        for k,a in enumerate(L):
            if a:
                for j,d in enumerate(D[k]):
                    if d:P[i][j]+=a*d
    return P

def check(X,Y,wants,nonnegative=False):
    m,k,r=len(X),len(Y),len(Y[0]); W=sorted(set(wants))
    o=2*m+k; n=o+2*r
    A=[[0]*n for i in range(n)]
    def assign(M,i,j,x):M[i][j]=M[j][i]=x
    def total(W):
        return sum(W[i][j]*W[i][h]*W[j][h] for i,j,h in combinations(range(n),3))
    for i in range(m):
        for a in range(2):
            for w in range(k):assign(A,2*i+a,2*m+w,X[i][w])
    for j in range(r):
        for b in range(2):
            for w in range(k):assign(A,2*m+w,o+2*j+b,Y[w][j])
    if nonnegative:
        for i,j in W:
            for a,b in [(0,0),(0,1),(1,0),(1,1)]:assign(A,2*i+a,o+2*j+b,1)
    M=sum(x!=0 for row in X for x in row)+sum(y!=0 for row in Y for y in row)
    assert sum(bool(a) for row in A for a in row)//2 == 2*M+(4*len(W) if nonnegative else 0)
    D=[[0]*n for i in range(n)];seen=set(); A0=total(A); t=A0; seenrank=0
    if not nonnegative:assert A0==0
    for i,j in W:
        p=sum(X[i][w]*Y[w][j] for w in range(k))
        for a,b,c in [(0,0,1),(0,1,-1),(1,0,-1),(1,1,1)]:
            z=(2*i+a,o+2*j+b)
            assert z not in seen;seen.add(z);assign(D,*z,c)
            G=[[a+d for a,d in zip(U,V)] for U,V in zip(A,D)]
            if nonnegative:assert all(x>=0 for row in G for x in row)
            C=total(G)
            assert C-t==p*c;t=C
            P=matmul(A,D)
            h=rank(P);seenrank=max(seenrank,h);assert h<=2
            assert sum(bool(x) for row in P for x in row)<=2*M+8*len(W)*(nonnegative)
            assert total(D)==0
        assert t==A0 and not any(map(any,P))
    assert len(seen)==4*len(W)
    return seenrank

assert check([[1,0]],[[0],[1]],[(0,0)])==2
r=Random(482)
for n in range(400):
    m,k,d=[r.randrange(1,5) for j in range(3)]
    X=[[Q(r.randrange(-4,5),r.randrange(1,6)) for j in range(k)] for i in range(m)]
    Y=[[Q(r.randrange(-4,5),r.randrange(1,6)) for j in range(d)] for i in range(k)]
    W=[(r.randrange(m),r.randrange(d)) for _ in range(r.randrange(9))]
    check(X,Y,W)
    if n%4==0:
        X=[[abs(x) for x in v] for v in X];Y=[[abs(x) for x in v] for v in Y]
        check(X,Y,W,True)
print('400 signed rational and 100 nonnegative inputs: every prefix, explicit rank and full cancellation checked')
