"""Exact finite residual after robust within-/cross-component very-good reductions."""
from itertools import combinations
from math import factorial
from fractions import Fraction
from collections import Counter
from functools import lru_cache
from vi5_robust_types import typ, robust, assemble, getcl

@lru_cache(None)
def local_poly(L,edges):
    pre=[sum(1<<i for i,j in edges if j==v) for v in range(L+1)]
    allbits=(1<<(L+1))-1
    @lru_cache(None)
    def count_local(placed):
        if placed==allbits:return Counter({-1:1})
        out=Counter()
        for i in range(L+1):
            if (placed>>i)&1 or pre[i]&~placed:continue
            d=count_local(placed|(1<<i))
            if i==0:out[placed.bit_count()]+=d[-1]
            else:out.update(d)
        return out
    a=count_local(0)
    Q=[Fraction(a[d],factorial(d)*factorial(L-d)) for d in range(L+1)]
    return Q

def count(n,E):
    V=tuple(range(n)); C=getcl(V,E)
    if any((i,i) in C for i in V):return 0
    unseen=set(V[1:]); comps=[]
    while unseen:
        A={min(unseen)}
        while True:
            B=A|{i for i,j in E if i in unseen and j in A}|{j for i,j in E if i in A and j in unseen}
            if A==B:break
            A=B
        unseen-=A; comps.append(sorted(A))
    P=[Fraction(1)]
    for A in comps:
        vals=(0,*A); L=len(A); idx={v:i for i,v in enumerate(vals)}
        Q=local_poly(L,tuple(sorted((idx[i],idx[j]) for i,j in E if i in idx and j in idx)))
        R=[Fraction(0)]*(len(P)+L)
        for i,v in enumerate(P):
            for j,w in enumerate(Q):R[i+j]+=v*w
        P=R
    answer=sum(p*factorial(j)*factorial(n-1-j) for j,p in enumerate(P))
    assert answer.denominator==1
    return answer.numerator

T=[]
for k in range(1,5):
    T0=typ(k)
    survivors=[(k,H) for H in T0 if not robust(range(k+1),H,0)]
    assert (len(T0),len(survivors))==[(2,2),(4,4),(19,11),(107,32)][k-1]
    T+=survivors
adj={i:set() for i in range(len(T))}
for i,j in combinations(range(len(T)),2):
    if robust(*assemble([T[i],T[j]]),0):adj[i].add(j);adj[j].add(i)

counts=Counter(); worst=(Fraction(1),None); by_size=Counter()
def go(W,X):
    global worst
    counts['independent families']+=1
    if any(len(T[i][1])>T[i][0] for i in W):
        counts['cyclic']+=1
        V,E=assemble([T[i] for i in W])
        if not robust(V,E,0,marked=True):
            counts['need arithmetic']+=1; by_size[len(V)]+=1
            z=count(len(V),E); C=getcl(V,E); best=Fraction(0)
            for i,j in combinations(V,2):
                if (i,j) in C or (j,i) in C:continue
                c=count(len(V),E+[(i,j)])
                best=max(best,Fraction(min(c,z-c),z))
            assert 3*best>=1,(W,best)
            if best<worst[0]:worst=(best,W)
    for j,i in enumerate(X):go(W+[i],[k for k in X[j+1:] if k not in adj[i]])
go([],list(range(len(T))))
print(dict(counts),dict(sorted(by_size.items())),worst)
