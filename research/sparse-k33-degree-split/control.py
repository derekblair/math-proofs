from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial,prod
from random import Random

def mat(A,B):
    # Literal backend for this replay, not implementation of an FMM exponent.
    return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]

def direct(G,W,D):
    n=len(G)
    z=Counter()
    for xs in product(range(n),repeat=3):
        for ys in product(range(n),repeat=3):
            v=prod(W[i][j][xs[i]][ys[j]] for i in range(3) for j in range(3))
            k=tuple(len(G[u])>D for u in (*xs,*ys))
            z[k]+=v
    return z

def split(G,W,D):
    n=len(G); mask2=[tuple(u for u in range(n) if bool(len(G[u])>D)==t) for t in (0,1)]
    z={}; paths=Counter()
    for tag in product((0,1),repeat=6):
        if all(tag[:3]) or all(tag[3:]):
            left=all(tag[:3])
            # Transpose the roles as well as weights if the all-high side is the right.
            V=W if left else [[list(map(list,zip(*W[i][j]))) for i in range(3)] for j in range(3)]
            Q=mask2[1]
            if not Q:
                z[tag]=0
                continue
            trip=list(product(Q,repeat=3))
            C=[]
            for j,t in enumerate(tag[3:] if left else tag[:3]):
                qmap={xyz:0 for xyz in trip}
                if t:
                    pair=list(product(Q,repeat=2))
                    A=[[V[0][j][x][y]*V[1][j][b][y] for y in Q] for x,b in pair]
                    B=[[V[2][j][c][y] for c in Q] for y in Q]
                    for (x,b),v in zip(pair,mat(A,B),strict=True):
                        for c,s in zip(Q,v,strict=True):qmap[x,b,c]=s
                    paths["high-center"]+=1
                else:
                    for y in mask2[0]:
                        qs=sorted(G[y].intersection(Q))
                        for xs in product(qs,repeat=3):
                            qmap[xs]+=prod(V[i][j][xs[i]][y] for i in range(3))
                    paths["low-center"]+=1
                C.append(qmap)
            z[tag]=sum(prod(A[xyz] for A in C) for xyz in trip)
        else:
            i=tag[:3].index(0);j=tag[3:].index(0)
            p,r=[b for b in range(3) if b!=i]
            q,s=[b for b in range(3) if b!=j]
            val=0
            for x in mask2[0]:
                for y in sorted(G[x].intersection(mask2[0])):
                    P=sorted(G[y].intersection(mask2[tag[p]]));R=sorted(G[y].intersection(mask2[tag[r]]))
                    Q=sorted(G[x].intersection(mask2[tag[3+q]]));S=sorted(G[x].intersection(mask2[tag[3+s]]))
                    if not P or not R or not Q or not S:continue
                    A=[[W[p][j][u][y]*W[i][q][x][v]*W[p][q][u][v] for v in Q] for u in P]
                    B=[[W[r][j][u][y]*W[r][q][u][v] for u in R] for v in Q]
                    C=[[W[i][s][x][v]*W[r][s][u][v] for v in S] for u in R]
                    E=[[W[p][s][u][v] for u in P] for v in S]
                    X,Y=mat(A,B),mat(C,E)
                    val+=W[i][j][x][y]*sum(X[h][k]*Y[k][h] for h in range(len(P)) for k in range(len(R)))
                    paths["fixed-edge"]+=1
            z[tag]=val
    return z,paths

def fixtures():
    # Each role has a different high/low representative. One claimed
    # assignment per mask is nonzero with independent signs. Structural
    # degree always uses the original support, including zero-weight edges.
    G=[set() for _ in range(18)]
    for a in range(12):
        for b in range(a+1,12):G[a].add(b);G[b].add(a)
    for a in range(6):G[a].add(12+a);G[12+a].add(a)
    W=[[[[0 for _ in G] for _ in G] for j in range(3)] for i in range(3)]
    for i in range(3):
        for j in range(3):
            for a in (i,i+6):
                for b in (j+3,j+9):
                    W[i][j][a][b]=(-1)**(i+j+a*b)*(1+(i+j+a+b)%4)
    got,p=split(G,W,11)
    assert len(got)==64 and all(got.values())
    for k,v in got.items():
        x=[i if k[i] else i+6 for i in range(6)]
        assert v==prod(W[i][j][x[i]][x[j+3]] for i in range(3) for j in range(3))
    print("all-64 signed role masks",len(got),"nonzero:",sum(v!=0 for v in got.values()),"routes",dict(sorted(p.items())))
    return p

def partitions(n,word=()):
    if len(word)==n:
        yield word
        return
    for k in range(max(word,default=-1)+2):yield from partitions(n,word+(k,))

def quotient(w):
    E=[(i,j) for i in range(3) for j in range(3,6)]
    n=len(w); ans=0; diff=0; actual=0
    for p in partitions(6):
        if any(p[i]==p[j] for i,j in E):continue
        d=max(p)+1
        mult=(-1)**(6-d)*prod(factorial(p.count(a)-1) for a in range(d))
        f=sum(prod(w[x[p[i]]][x[p[j]]] for i,j in E) for x in product(range(n),repeat=d))
        ans+=mult*f
        if d<6:diff+=mult*f
    for x in product(range(n),repeat=6):
        if len(set(x))==6:actual+=prod(w[x[i]][x[j]] for i,j in E)
    assert actual==ans and actual%72==0
    return diff,actual

def make_rand(r,n):
    G=[set() for _ in range(n)]
    for a in range(n):
        for b in range(a+1,n):
            if r.randrange(5)>0:G[a].add(b);G[b].add(a)
    def w(a,b):return r.randint(-3,3) if b in G[a] else 0
    W=[[[[w(a,b) for b in range(n)] for a in range(n)] for j in range(3)] for i in range(3)]
    return G,W

r=Random(329261);paths=fixtures()
both=0
for e in range(30):
    n=4+e%3;G,W=make_rand(r,n)
    for D in (0,1,2,3,n):
        v,p=split(G,W,D)
        ref=direct(G,W,D)
        assert all(v[k]==ref[k] for k in v),(e,n,D)
        paths.update(p);both+=1
print("independent literal signed homomorphism/mask checks",both,"routes",dict(sorted(paths.items())))
for e in range(10):
    n=5+e%2;G,W=make_rand(r,n)
    w=[[0 for _ in G] for _ in G]
    for a in range(n):
        for b in range(a+1,n):
            if b in G[a]:w[a][b]=w[b][a]=r.randint(-3,3)
    got,_=split(G,[[w]*3]*3,2)
    q,inj=quotient(w)
    assert sum(got.values())+q==inj
print("ordinary-copy partition and automorphism divisor checks",10)
a=F(801,2000);omega=F(593,250);rect=F(813,250)
b=[1+a*omega,(1-a)*rect,1+2*a,3*(1-a)]
assert max(b)<F(39,20)
print("rectangular exponent budgets",*[str(v) for v in b])
a=F(413,1000)
assert max(1+a*omega,(1-a)*(1+omega),1+2*a)<F(99,50)
print("K33-SIGNED-EXACT-CONTROLS-PASS")

def small(G,W,D):
    s,t=len(W),len(W[0])
    masks=[tuple(x for x,A in enumerate(G) if int(len(A)>D)==i) for i in (0,1)]
    total=0
    for h in product((0,1),repeat=s+t):
        if all(h[:s]) or all(h[s:]):
            left=all(h[:s])
            U,V=(s,t) if left else (t,s)
            Z=W if left else [[list(map(list,zip(*W[i][j]))) for i in range(s)] for j in range(t)]
            other=h[s:] if left else h[:s]
            X=list(product(masks[1],repeat=U))
            sums=[]
            for j,c in enumerate(other):
                C={x:0 for x in X}
                if not c:
                    for y in masks[0]:
                        for x in product(G[y].intersection(masks[1]),repeat=U):
                            C[x]+=prod(Z[i][j][x[i]][y] for i in range(U))
                else:
                    # Generic independent literal matrix flattening for U=1,2,3.
                    Q=masks[1]
                    pairs=list(product(Q,repeat=U-1))
                    A=[[prod(Z[i][j][x[i]][y] for i in range(U-1)) for y in Q] for x in pairs]
                    B=[[Z[U-1][j][z][y] for z in Q] for y in Q]
                    if Q:
                        for x,row in zip(pairs,mat(A,B),strict=True):
                            for z,v in zip(Q,row,strict=True):C[x+(z,)]=v
                sums.append(C)
            total+=sum(prod(C[x] for C in sums) for x in X)
        else:
            i,j=h[:s].index(0),h[s:].index(0)
            L=[p for p in range(s) if p!=i];R=[q for q in range(t) if q!=j]
            for a in masks[0]:
                for b in G[a].intersection(masks[0]):
                    P={p:G[b].intersection(masks[h[p]]) for p in L}
                    Q={q:G[a].intersection(masks[h[s+q]]) for q in R}
                    if len(L)<=1:
                        xsum=0
                        for x in P[L[0]] if L else (None,):
                            xcost=W[L[0]][j][x][b] if L else 1
                            xsum+=xcost*prod(sum(W[i][q][a][y]*(W[L[0]][q][x][y] if L else 1) for y in Q[q]) for q in R)
                    else:
                        assert len(R)<=1
                        xsum=0
                        for y in Q[R[0]] if R else (None,):
                            ycost=W[i][R[0]][a][y] if R else 1
                            xsum+=ycost*prod(sum(W[p][j][x][b]*(W[p][R[0]][x][y] if R else 1) for x in P[p]) for p in L)
                    total+=W[i][j][a][b]*xsum
    return total
for s,t in product(range(1,4),repeat=2):
    if s==t==3:continue
    for k in range(5):
        G,W=make_rand(r,5)
        W=[A[:t] for A in W[:s]]
        val=sum(prod(W[i][j][x[i]][x[s+j]] for i in range(s) for j in range(t))
                for x in product(range(5),repeat=s+t))
        for D in (0,1,2,3,4):
            assert small(G,W,D)==val,(s,t,k,D)
print("proper smaller biclique direct controls",200)
full=[set(range(6))-{i} for i in range(6)]
w=[[0 if i==j else -2 for j in range(6)] for i in range(6)]
got,_=split(full,[[w]*3]*3,4)
q,inj=quotient(w)
assert sum(got.values())+q==inj and inj//72==10*(-2)**9
print("signed complete-graph ordinary K3,3 fixture",inj//72)
print("K33-FULL-COLD-PASS")
