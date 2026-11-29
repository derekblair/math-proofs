from tree import Intern
from collections import Counter
from itertools import combinations
from random import Random

def count(L,radius,mark=None):
    S=mark if mark is not None else Counter()
    ids=sorted(L,key=lambda i:(radius[i],i))
    T0=Intern(max((x+1 for A in L.values() for x in A),default=1),S)
    roots={i:T0.root(A) for i,A in L.items()}
    V=[];VR=[];E={};T=Counter();P={}
    for i in ids:
        A=L[i]
        for j,b in enumerate(VR):
            d=T0.diff(roots[i],b,2*radius[i]+1)
            if len(d)<=2*radius[i]:break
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
    assert Z>=0 and Z%4==0 and all(len(E[i])<=2*radius[i] for i in E)
    if mark is not None:mark['greedy types']+=t
    return Z//4,t

def brute(L):
    return sum((q:=len(L[i]&L[j]))*(q-1)//2 for i,j in combinations(sorted(L),2))

def witness(L,radius,rs):
    L={i:set(A) for i,A in L.items()};allv={(0,i) for i in L}|{(1,j) for j in rs}
    def induced(ex):
        right={v for s,v in ex if s==1}
        return {i:A-right for i,A in L.items() if (0,i) not in ex}
    def constrained(T,omit):
        S=sorted(T)
        return sum((-1)**len(z)*count(induced(omit|set(z)),radius)[0]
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


def radius_modal(L,r0):
    if not L:return {}
    d=Counter(map(len,L.values()))
    modal=min(d,key=lambda i:(-d[i],i))
    return {i:r0+abs(len(A)-modal) for i,A in L.items()}

S=Counter();rng=Random(97213)
for _ in range(600):
    n=rng.randrange(1,26);m=rng.randrange(1,36);k=rng.randrange(1,8)
    V=[{x for x in range(m) if rng.randrange(4)<2} for _ in range(k)]
    r={i:rng.randrange(0,10) for i in range(n)}
    L={i:rng.choice(V)^set(rng.sample(range(m),rng.randrange(min(r[i],m)+1))) for i in range(n)}
    c,t=count(L,r,S);assert t<=k and c==brute(L)
    S['heterogeneous fixtures']+=1
    if c and S['witness fixtures']<50:
        witness(L,r,range(m));S['witness fixtures']+=1

# Explicit small degree-visible outlier family; all heavy sets are distinct
# affine partial graphs, normal rows have equal degree and fixed radius zero.
p=13;d=11;dlt=5;k=3;n=180;W=5*p
V=[set(range(W+i*d,W+(i+1)*d)) for i in range(k)]
L={i:V[i%k].copy() for i in range(n)}
heavy=[3*i for i in range(30)]
A=[(a,b) for a in range(p) for b in range(p)]
E=[{p*x+(a*x+b)%p for x in range(dlt)} for a,b in A[:len(heavy)]]
assert all(len(A&B)<=1 for A,B in combinations(E,2))
for i,H in zip(heavy,E):L[i]|=H
rr=radius_modal(L,0)
assert all(rr[i]==(dlt if i in heavy else 0) for i in L)
c,t=count(L,rr,S);assert t==k and c==brute(L)
for r in (0,1,2,d):
    D0=Counter()
    c0,t0=count(L,{i:r for i in L},D0);assert c0==c
    if r<=2:assert t0>=len(heavy)+k
    print('uniform radius',r,'prototypes',t0,'mismatch emissions',D0['reported differences incl cutoffs'])
# Add a disjoint right-column region with a second affine family,
# deliberately forcing spread in the other orientation too.
opp=[{p*x+(a*x+b)%p for x in range(dlt)} for a in range(2) for b in range(p)]
offset=W+k*d
for j,Q in enumerate(opp):
    for i in Q:L[i].add(offset+j)
assert all(len(Q&R)<=1 for Q,R in combinations(opp,2))
assert all(len(L[i]-V[i%k])==abs(len(L[i])-d) for i in L)
budget=radius_modal(L,0)
assert c!=brute(L) and all(budget[i]==len(L[i]-V[i%k]) for i in L)
c,t=count(L,budget,S);assert t==k and c==brute(L)
S['bilateral affine-noise fixtures']+=1
print('PASS',dict(sorted(S.items())))
