import random
from itertools import combinations
from prior import brute, chart, cut_terms

def gram(a,b,r):
    z=[[0]*r for _ in range(r)]
    for x,y in zip(a,b):
        for i in range(r):
            for j in range(r):
                z[i][j]+=x[i]*y[j]
    return z

def contract(X,Y,B):
    col=[set() for _ in Y]
    for i,row in enumerate(B):
        for j in row:col[j].add(i)
    rows=list(map(frozenset,B)); cols=list(map(frozenset,col))
    if len(set(cols))<len(set(rows)):
        a,b,c,d=contract(Y,X,col)
        return b,a,c,d
    types=sorted(set(tuple(sorted(x)) for x in rows)); r=len(types)
    ids={t:i for i,t in enumerate(types)}
    a=[ids[tuple(sorted(x))] for x in rows]
    D=[a.count(i) for i in range(r)]
    V=[[int(j in t) for t in types] for j in range(len(Y))]
    L=[[0]*r for _ in X]
    for i,N in enumerate(X):
        for j in N:L[i][a[j]]+=1
    R=[[sum(V[k][j] for k in N) for j in range(r)] for N in Y]
    P,LL,RR,RV=gram(V,V,r),gram(L,L,r),gram(R,R,r),gram(R,V,r)
    UL=[[0]*r for _ in range(r)]
    for i,x in enumerate(a):
        for j in range(r):UL[x][j]+=L[i][j]
    return (sum(LL[i][j]*P[i][j] for i in range(r) for j in range(r)),
            sum(D[i]*RR[i][i] for i in range(r)),
            sum(UL[i][j]*RV[i][j] for i in range(r) for j in range(r)),
            sum(D[i]*D[j]*P[i][j]**2 for i in range(r) for j in range(r)))

def trace(G,audit):
    if len(G)<=1:return 0
    l=len(G)//2
    X=[{j for j in row if j<l} for row in G[:l]]
    Y=[{j-l for j in row if j>=l} for row in G[l:]]
    B=[{j-l for j in row if j>=l} for row in G[:l]]
    vals=contract(X,Y,B)
    if audit:assert vals==cut_terms(X,Y,*chart(B,len(Y)))
    w,x,c,v=vals
    return trace(X,audit)+trace(Y,audit)+4*(w+x+c)+2*v

def count(G,audit):
    tr=trace(G,audit)
    D=list(map(len,G))
    assert (tr-2*sum(x*x for x in D)+sum(D))%8==0
    return (tr-2*sum(x*x for x in D)+sum(D))//8

def gen(n,edges):
    G=[set() for _ in range(n)]
    for x,y in edges:G[x].add(y);G[y].add(x)
    return G

rng=random.Random(178182)
for i in range(520):
    n=2+rng.randrange(16);p=rng.randrange(101)
    G=gen(n,((x,y) for x,y in combinations(range(n),2) if rng.randrange(100)<p))
    assert count(G,True)==brute(G)
for s,r in ((32,13),(64,25),(96,41),(128,64)):
    masks=[1<<j for j in range(r)]+[(1<<r)-1]*(s-r)
    G=gen(2*s,[(i,i+1) for i in range(0,s,2)]+[(s+i,s+i+1) for i in range(0,s,2)]+
        [(i,s+j) for i in range(s) for j,M in enumerate(masks) if M>>(i%r)&1])
    truth=sum((c:=len(x&y))*(c-1)//2 for x,y in combinations(G,2))//2
    assert count(G,False)==truth
print("PASS 520 all-term Walsh and unlabeled cycle controls; 4 high-rank structured codegree controls")
