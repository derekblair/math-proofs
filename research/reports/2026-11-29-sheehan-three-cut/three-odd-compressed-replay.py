"""Exact replay of the cubic-suppression criterion on three pentagons."""
from itertools import combinations
from functools import lru_cache

def edges(c):return {tuple(sorted((x,y))) for x,y in zip(c,c[1:]+c[:1])}
N=15
R=(0,5,7,10,8,12,14,1,3,13,11,9,6,4,2)
B=tuple(tuple(range(i,i+5)) for i in (0,5,10))
M={(1,2),(3,4),(6,7),(8,9),(11,12),(13,14)}
RM=edges(R)|M
B0=set().union(*(edges(v) for v in B))
assert M<=B0 and not edges(R)&B0
D={0,5,10};K=tuple(v for v in R if v not in D)
F=edges(K)-edges(R)
assert F=={(2,7),(7,8)} and not F&M
K0=edges(K)|M
assert all(sum(v in e for e in K0)==3 for v in K)
assert all((K.index(a)-K.index(b))%2 for a,b in K0)

@lru_cache(None)
def matched(S):
    if not S:return True
    if len(S)%2:return False
    a=min(S)
    return any(tuple(sorted((a,b))) in B0 and matched(S-{a,b}) for b in S-{a})
assert all(not matched(frozenset((R+R)[i:i+l])) for i in range(N) for l in range(1,N+1))

def cycles(V,E):
    t=min(V)
    def search(P,S):
        if not S:
            if tuple(sorted((P[-1],t))) in E and P[1]<P[-1]:yield edges(P)
            return
        for y in S:
            if tuple(sorted((P[-1],y))) in E:yield from search(P+(y,),S-{y})
    return list(search((t,),set(V)-{t}))
# A Hamilton cycle through both compressed edges lifts uniquely.
sub=[a for a in cycles(K,K0) if F<=a]
full=cycles(R,RM)
assert len(sub)==len(full)==4
# Disjoint protected edges need not obey the parity conclusion.
Q={(a,b) for a in range(3) for b in range(3,6)}
assert sum({(0,3),(1,4)}<=C for C in cycles(range(6),Q))==3
print("all 225 red windows fail matching, four explicit cubic-lift cycles including the reference, K3,3 disjoint-edge count 3")
