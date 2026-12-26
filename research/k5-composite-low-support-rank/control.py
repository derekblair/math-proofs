from fractions import Fraction as F
from itertools import product
from random import Random
from collections import Counter

def inv(M):
    k=len(M)
    A=[list(row)+[F(i==j) for j in range(k)] for i,row in enumerate(M)]
    for i in range(k):
        j=next(j for j in range(i,k) if A[j][i])
        A[i],A[j]=A[j],A[i]
        p=A[i][i]; A[i]=[x/p for x in A[i]]
        for j in range(k):
            if j==i: continue
            p=A[j][i]
            if p: A[j]=[x-p*y for x,y in zip(A[j],A[i])]
    return [a[k:] for a in A]
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def bisect(A,yes):
    assert A
    while len(A)>1:
        b=len(A)//2; A=A[:b] if yes(A[:b]) else A[b:]
    return A[0]
def factors(m,n,f):
    I,J=m,n
    P=inv([[f(i,j) for j in J] for i in I])
    return P
def skeleton(I,J,rows,cols,f):
    P=factors(I,J,f)
    return [[dot([f(g,j) for j in J],p) for p in zip(*P)] for g in rows],[[f(i,h) for h in cols] for i in I]
def gram(U,V,S,T):
    r=len(V)
    return sum(sum(U[g][i]*U[g][j] for g in S)*sum(V[i][h]*V[j][h] for h in T)
               for i,j in product(range(r),repeat=2))
def support(D,L,stat):
    I=[];J=[]
    sparse=[(c,d) for c,d in product(L,repeat=2) if D[c][d]]
    f=lambda c,d:D[c][d]
    while True:
        U,V=skeleton(I,J,L,L,f)
        def norm(S,T):
            p=[(c,d) for c,d in sparse if c in S and d in T]
            r=len(V)
            ans=len(p)-2*sum(sum(U[c][i]*V[i][d] for i in range(r)) for c,d in p)+gram(U,V,S,T)
            assert ans==sum((D[c][d]-dot(U[c],[V[i][d] for i in range(r)]))**2 for c in S for d in T)
            stat["supportNorms"]+=1
            return ans
        if norm(L,L)==0: return U,V
        c=bisect(L,lambda S:norm(S,L)>0); d=bisect(L,lambda T:norm([c],T)>0)
        assert c not in I and d not in J
        I.append(c);J.append(d)
def fit(W,n,stat):
    L=list(range(n)); D=[[F(bool(w)) for w in row] for row in W[2,3]]
    X,Y=support(D,L,stat)
    G=[(a,b) for a,b in product(L,repeat=2) if W[0,1][a][b]]
    T=[(c,d) for c,d in product(L,repeat=2) if D[c][d]]
    rows=list(range(len(G))); cols=list(range(len(T)))
    lookup={e:i for i,e in enumerate(T)}
    def fc(g,c):
        a,b=G[g];return W[0,2][a][c]*W[1,2][b][c]
    def fd(g,d):
        a,b=G[g];return W[0,3][a][d]*W[1,3][b][d]
    def H(g,t):
        c,d=T[t];return fc(g,c)*fd(g,d)
    I=[]; J=[]
    while True:
        U,V=skeleton(I,J,rows,cols,H)
        def norm(S,A,B):
            r=len(V)
            req=[h for h,(c,d) in enumerate(T) if c in A and d in B]
            ans=gram(U,V,S,req)
            for g in S:
                for j in range(len(Y)):
                    ca=sum(X[c][j]*fc(g,c)**2 for c in A)
                    db=sum(Y[j][d]*fd(g,d)**2 for d in B)
                    ans+=ca*db
                    for i,p in enumerate(I):
                        ca=sum(X[c][j]*fc(g,c)*fc(p,c) for c in A)
                        db=sum(Y[j][d]*fd(g,d)*fd(p,d) for d in B)
                        ans-=2*U[g][i]*ca*db
            literal=sum((H(g,h)-sum(U[g][i]*V[i][h] for i in range(r)))**2 for g in S for h in req)
            assert ans==literal>=0
            stat["compositeNorms"]+=1
            return ans
        if norm(rows,L,L)==0: return G,I,U,fc,fd
        g=bisect(rows,lambda S:norm(S,L,L)>0)
        c=bisect(L,lambda A:norm([g],A,L)>0)
        d=bisect(L,lambda B:norm([g],[c],B)>0)
        h=lookup[c,d]
        assert g not in I and h not in J
        I.append(g);J.append(h);stat["compositePivots"]+=1

rng=Random(207642); stats=Counter()
for trial in range(54):
    n=1+trial%4; L=range(n)
    W={ij:[[F(rng.randint(-3,3),rng.choice([1,2,4])) for _ in L] for _ in L]
       for ij in ((i,j) for i in range(5) for j in range(i+1,5))}
    if trial%3:
        W[2,3]=[[F(rng.choice([-2,-1,1,3]) if (trial%3==1 or c%2==d%2) else 0) for d in L] for c in L]
    G,I,U,fc,fd=fit(W,n,stats)
    ans=F(0)
    for i,p in enumerate(I):
        E=[sum(U[g][i]*W[0,1][a][b]*W[0,4][a][e]*W[1,4][b][e] for g,(a,b) in enumerate(G)) for e in L]
        ans+=sum(E[e]*fc(p,c)*fd(p,d)*W[2,3][c][d]*W[2,4][c][e]*W[3,4][d][e] for c,d,e in product(L,repeat=3))
    literal=F(0)
    for p in product(L,repeat=5):
        v=F(1)
        for (i,j),entry in W.items(): v*=entry[p[i]][p[j]]
        literal+=v
    assert ans==literal
    stats["signedOracles"]+=1;stats["nonzeroOracles"]+=bool(ans)
print(dict(sorted(stats.items())))
