from tree import Intern
from collections import Counter
from itertools import combinations
from random import Random

def count(L,r,mark=None):
    S=mark if mark is not None else Counter()
    ids=sorted(L,key=lambda i:(len(L[i]),i))
    T0=Intern(max((x+1 for A in L.values() for x in A),default=1),S)
    roots={i:T0.root(A) for i,A in L.items()}
    V=[];VR=[];E={};T=Counter();P={}
    for i in ids:
        A=L[i]
        for j,b in enumerate(VR):
            d=T0.diff(roots[i],b,2*r+1)
            if len(d)<=2*r:break
        else:
            j=len(V);V.append(A);VR.append(roots[i]);d={}
        # Independent exact validation of signed extraction on all chosen rows.
        B=V[j]
        assert d==({x:1 for x in A-B}|{x:-1 for x in B-A})
        P[i]=j;T[j]+=1;E[i]=d
    t=len(V);F=[Counter() for _ in V];R={};J=[Counter() for _ in V];N=Counter()
    for i,H in E.items():
        a=P[i];F[a].update(H)
        R[i]=[sum(w for x,w in H.items() if x in B) for B in V]
        for b,q in enumerate(R[i]):J[a][b]+=q
        for x,xx in H.items():
            for y,yy in H.items():N[x,y]+=xx*yy
    K=[[len(A&B) for B in V] for A in V]
    base=sum(T[a]*T[b]*K[a][b]**2 for a in range(t) for b in range(t))
    cross2=sum(T[b]*R[i][b]**2 for i in E for b in range(t))
    crossT=sum(J[a][b]*J[b][a] for a in range(t) for b in range(t))
    baseCross=sum(K[a][b]*T[b]*J[a][b] for a in range(t) for b in range(t))
    baseRes=sum(K[a][b]*sum(x*F[b][y] for y,x in F[a].items()) for a in range(t) for b in range(t))
    crossRes=sum(R[i][b]*sum(w*F[b][x] for x,w in E[i].items()) for i in E for b in range(t))
    res=sum(w*w for w in N.values())
    norm=base+2*cross2+2*crossT+4*baseCross+2*baseRes+4*crossRes+res
    D=Counter(x for A in L.values() for x in A)
    Z=norm-sum(len(A)**2 for A in L.values())-sum(d*(d-1) for d in D.values())
    assert Z>=0 and Z%4==0 and max(map(len,E.values()),default=0)<=2*r
    if mark is not None:mark['greedy types']+=t
    return Z//4,t

def brute(L):
    return sum((q:=len(L[i]&L[j]))*(q-1)//2 for i,j in combinations(sorted(L),2))

def witness(L,r,rs):
    L={i:set(A) for i,A in L.items()};allv={(0,i) for i in L}|{(1,j) for j in rs}
    def induced(ex):
        right={v for s,v in ex if s==1}
        return {i:A-right for i,A in L.items() if (0,i) not in ex}
    def constrained(T,omit):
        S=sorted(T)
        return sum((-1)**len(z)*count(induced(omit|set(z)),r)[0]
                   for k in range(len(S)+1) for z in combinations(S,k))
    T=set()
    while len(T)<4:
        C=sorted(allv-T);z=constrained(T,set())
        assert z>0
        while len(C)>1:
            m=len(C)//2;A=set(C[:m])
            if z>constrained(T,A):C=C[:m]
            else:C=C[m:]
        T.add(C[0])
    lhs=[x for s,x in T if s==0];rhs=[x for s,x in T if s==1]
    assert len(lhs)==len(rhs)==2 and all(set(rhs)<=L[x] for x in lhs)
    return T

S=Counter();rng=Random(766)
for _ in range(500):
    n=rng.randrange(1,25);m=rng.randrange(1,24);k=rng.randrange(1,8);r=rng.randrange(0,7)
    V=[{x for x in range(m) if rng.random()<.4} for i in range(k)]
    L={i:rng.choice(V)^set(rng.sample(range(m),rng.randrange(min(r,m)+1))) for i in range(n)}
    c,t=count(L,r,S);assert t<=k and c==brute(L)
    S['count fixtures']+=1
    if c and S['witness fixtures']<60:
        witness(L,r,range(m));S['witness fixtures']+=1

for q in (2,3,4):
    n=q**4;k=q;d=q*q
    V=[set(range(i*d,(i+1)*d)) for i in range(k)]
    L={i:V[i%k]^{i} for i in range(n)}
    C={j:frozenset(i for i in range(n) if j in L[i]) for j in range(n)}
    assert len(set(map(frozenset,L.values())))==len(set(C.values()))==n
    c,t=count(L,1,S);assert t<=k and c==brute(L)
    S['no-twin synthetic fixtures']+=1
print('PASS',dict(sorted(S.items())))

# all pair thresholds, including unequal IDs and equal interned canonical rows.
T=Intern(35,S)
for _ in range(240):
    A={x for x in range(35) if rng.randrange(3)==0}
    B={x for x in range(35) if rng.randrange(3)==0}
    a,b=T.root(A),T.root(B)
    X={x:1 for x in A-B}|{x:-1 for x in B-A}
    assert (a==b)==(A==B)
    for cap in (1,2,4,8,16,36):
        Y=T.diff(a,b,cap);assert Y==dict(sorted(X.items())[:cap])
del T
print('PASS exact intern-tree query controls',dict(sorted(S.items())))
