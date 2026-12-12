"""Deterministic bounded scout for inadequacy of the scalar-path obstruction."""
import random
from itertools import combinations
from exact import certify,cycle_basis
from tiny import path_obstruction
from boundary import solve
R=random.Random(947301)
def graph(n):
    while True:
        A=list(range(n))*3;R.shuffle(A);E=sorted(tuple(sorted(A[i:i+2]))for i in range(0,3*n,2))
        if any(a==b for a,b in E)or len(set(E))!=len(E):continue
        if connected(E,set()):return E
def connected(E,S):
    A={x:set()for p in E for x in p}
    for i,(a,b) in enumerate(E):
        if i not in S:A[a].add(b);A[b].add(a)
    Q=[min(A)];T=set(Q)
    for x in Q:
        for y in sorted(A[x]-T):Q.append(y);T.add(y)
    return len(T)==len(A)
def cycles(E):
    A={x:[]for p in E for x in p}
    for i,(a,b) in enumerate(E):A[a].append((b,i));A[b].append((a,i))
    for r in A:
        def dfs(x,seen,es):
            for y,e in A[x]:
                if y==r:
                    if len(seen)>=3:yield frozenset((*es,e))
                elif y>r and y not in seen:yield from dfs(y,seen|{y},(*es,e))
        yield from dfs(r,{r},())
def random_flow(E,B):
    P=[0]*len(E)
    for F in B:
        x=R.randrange(8)
        for i in F:P[i]^=x
    return P
for n in (8,10,12):
    tried=0
    for _ in range(12):
        E=graph(n);B=list(cycle_basis(E))
        SS=sorted({C for C in cycles(E)if connected(E,C)},key=lambda c:(-len(c),tuple(c)))
        for _ in range(350):
            P=random_flow(E,B)
            if not all(P):continue
            for S in SS[:12]:
                tried+=1
                if path_obstruction(E,S,P):continue
                t,h=certify(E,S,P)
                if t is None:
                    assert h is not None and solve(E,S,P) is None
                    print('no scalar path, but genuine dual obstruction',n,len(E)-len(S),tried)
                    print('edges=',E,'S=',sorted(S),'phi=',P,'h=',sorted(h.items()))
                    raise SystemExit
    print('no witness through',n,'tests',tried)
