from fractions import Fraction as Q
from itertools import combinations, product
from random import Random
from collections import Counter

roles = tuple(combinations(range(5), 2))
stats = Counter()
def weight(W,a,x,b,y):
    return W[a,b][x][y] if a < b else W[b,a][y][x]
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def inv(M):
    k=len(M)
    A=[list(row)+[Q(i==j) for j in range(k)] for i,row in enumerate(M)]
    for i in range(k):
        j=next(j for j in range(i,k) if A[j][i])
        A[i],A[j]=A[j],A[i]
        t=A[i][i]; A[i]=[x/t for x in A[i]]
        for l in range(k):
            if l==i: continue
            q=A[l][i]
            if q: A[l]=[x-q*y for x,y in zip(A[l],A[i])]
    return [a[k:] for a in A]
def matrix_rank(M):
    if not M: return 0
    A=[row[:] for row in M]; r=0
    for i in range(len(A[0])):
        j=next((j for j in range(r,len(A)) if A[j][i]),None)
        if j is None: continue
        A[r],A[j]=A[j],A[r]
        for l in range(r+1,len(A)):
            q=A[l][i]/A[r][i]
            if q: A[l]=[x-q*y for x,y in zip(A[l],A[r])]
        r+=1
    return r

def fit(W,n,cap):
    g=[(a,b) for a,b in product(range(n),repeat=2) if W[0,1][a][b]]
    h=[(c,d) for c,d in product(range(n),repeat=2) if W[2,3][c][d]]
    def f(i,j):
        a,b=g[i]; c,d=h[j]
        return W[0,2][a][c]*W[1,2][b][c]*W[0,3][a][d]*W[1,3][b][d]
    def four(S,T,row,col,p):
        # Literal weighted K4 engine as an independent small oracle (not a benchmark).
        ans=Q(0)
        for i in S:
            a,b=g[i]
            for j in T:
                c,d=h[j]
                ans+=row[i]*col[j]*(W[0,2][a][c]**p)*(W[1,2][b][c]**p)*(W[0,3][a][d]**p)*(W[1,3][b][d]**p)
        return ans
    I=[]; J=[]; allS=list(range(len(g))); allT=list(range(len(h))); oneS=[Q(1)]*len(g); oneT=[Q(1)]*len(h)
    while True:
        P=inv([[f(i,j) for j in J] for i in I])
        U=[[dot([f(i,j) for j in J],col) for col in zip(*P)] for i in allS]
        V=[[f(i,j) for j in allT] for i in I]
        Uc=list(map(list,zip(*U))); k=len(I)
        def norm(S,T):
            ans=four(S,T,oneS,oneT,2)-2*sum(four(S,T,Uc[a],V[a],1) for a in range(k))
            ans+=sum(sum(U[i][a]*U[i][b] for i in S)*sum(V[a][j]*V[b][j] for j in T)
                     for a,b in product(range(k),repeat=2))
            literal=sum((f(i,j)-sum(U[i][a]*V[a][j] for a in range(k)))**2 for i in S for j in T)
            assert ans==literal>=0
            stats["restrictedK4Norms"]+=1
            return ans
        if not norm(allS,allT):
            stats["rankSuccesses"]+=1
            return g,I,U
        if len(I)>=cap:
            stats["rankCapRejects"]+=1
            return None
        S=allS
        while len(S)>1:
            l=len(S)//2; S=S[:l] if norm(S[:l],allT) else S[l:]
        T=allT
        while len(T)>1:
            l=len(T)//2; T=T[:l] if norm(S,T[:l]) else T[l:]
        i,j=S[0],T[0]
        assert i not in I and j not in J and f(i,j)!=sum(U[i][a]*V[a][j] for a in range(k))
        I.append(i); J.append(j); stats["pivots"]+=1

def count(W,n,unaries,fit_result):
    g,I,U=fit_result
    ans=Q(0)
    for t,i in enumerate(I):
        a,b=g[i]
        FC=[W[0,2][a][c]*W[1,2][b][c]*unaries[2][c] for c in range(n)]
        FD=[W[0,3][a][d]*W[1,3][b][d]*unaries[3][d] for d in range(n)]
        E=[unaries[4][e]*sum(U[j][t]*unaries[0][x]*unaries[1][y]*W[0,1][x][y]*W[0,4][x][e]*W[1,4][y][e]
                            for j,(x,y) in enumerate(g)) for e in range(n)]
        ans+=sum(FC[c]*FD[d]*E[e]*W[2,3][c][d]*W[2,4][c][e]*W[3,4][d][e]
                 for c,d,e in product(range(n),repeat=3))
    return ans
def literal(W,n,u):
    ans=Q(0)
    for p in product(range(n),repeat=5):
        v=Q(1)
        for x in range(5): v*=u[x][p[x]]
        for x,y in roles: v*=W[x,y][p[x]][p[y]]
        ans+=v
    return ans

def separation(n):
    S=[[Q(2 if i==j else 1) for j in range(n)] for i in range(n)]
    M=[[Q(i==j) for j in range(n)] for i in range(n)]
    W={key:(M if key in {(0,1),(2,3)} else
            [[Q(1,8) if i==j else Q(1) for j in range(n)] for i in range(n)] if key==(1,3) else S)
       for key in roles}
    for x,y in roles:
        row=[(a,b) for a,b in product(range(n),repeat=2) if W[x,y][a][b]]
        for z in set(range(5))-{x,y}:
            F=[[weight(W,x,a,z,c)*weight(W,y,b,z,c) for c in range(n)] for a,b in row]
            assert matrix_rank(F)==n
            stats["fullWedgeRanks"]+=1
    return W

rng=Random(20261204)
for n in range(2,9):
    W=separation(n)
    r=fit(W,n,1); assert r is not None and len(r[1])==1
    u=[[Q(rng.randint(-2,2)) for _ in range(n)] for _ in range(5)]
    assert count(W,n,u,r)==literal(W,n,u)
    stats["separationFamilies"]+=1
for trial in range(65):
    n=rng.randint(1,4)
    W={t:[[Q(rng.randint(-3,3),rng.choice([1,2,4])) for _ in range(n)] for _ in range(n)] for t in roles}
    u=[[Q(rng.randint(-2,2)) for _ in range(n)] for _ in range(5)]
    r=fit(W,n,n*n)
    assert r is not None
    expected=literal(W,n,u)
    assert count(W,n,u,r)==expected
    if fit(W,n,1) is None: stats["boundedRejectControls"]+=1
    stats["signedOracleCases"]+=1
    stats["nonzeroSignedCases"]+=bool(expected)
print(dict(sorted(stats.items())))
