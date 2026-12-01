#!/usr/bin/env python3
"""Exhaustive check of Lemma 7A (K4D12): every labeled graph J on 7 vertices with >= 16 edges
(complement <= 5 edges; 27,896 labeled graphs) satisfies: either J = K6 + a pendant vertex (42 labeled graphs), or
 (P6) every two distinct vertices are joined by a path on exactly 6 vertices, and
 (AH) no 4 vertices are pairwise non-Hamilton-connected (every set of pairwise non-HC vertices has size <= 3).
Also: every J with >= 18 edges is Hamilton-connected; for the pendant graphs the only non-P6 pair is {v, c}."""
import itertools
V=range(7); P=list(itertools.combinations(V,2))
def adj_of(comp):
    A=[[i!=j for j in V] for i in V]
    for a,b in comp: A[a][b]=A[b][a]=False
    return A
def path(A,a,b,n):
    def dfs(x,vis,cnt):
        if cnt==n: return x==b
        return any(dfs(y,vis|{y},cnt+1) for y in V if A[x][y] and y not in vis and (y!=b or cnt+1==n))
    return dfs(a,{a},1)
tot=pend=0
for m in range(6):
  for comp in itertools.combinations(P,m):
    tot+=1; A=adj_of(comp); e=21-m
    ham={pr:path(A,*pr,7) for pr in P}; p6={pr:path(A,*pr,6) for pr in P}
    degs=[sum(A[i]) for i in V]
    pendant = (e==16 and 1 in degs)
    if e>=18: assert all(ham.values()), comp
    if pendant:
        pend+=1; v=degs.index(1); c=[j for j in V if A[v][j]][0]
        assert [pr for pr in P if not p6[pr]]==[tuple(sorted((v,c)))], comp
        continue
    assert all(p6.values()), comp
    for S in itertools.combinations(V,4):
        assert any(ham[pr] for pr in itertools.combinations(S,2)), (comp,S)
print("OK", tot, "labeled graphs with >=16 edges;", pend, "pendant exceptions")
