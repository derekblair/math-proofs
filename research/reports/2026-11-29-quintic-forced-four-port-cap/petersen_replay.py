"""Exact skeleton facts and explicit spanning pair routing for the quintic cap."""
from collections import Counter
from itertools import combinations,pairwise
from functools import cache

V=tuple(range(10))
def edge(i,j):return tuple(sorted((i,j)))
rings = {(i,(i+1)%5) for i in range(5)} | {(5+i,5+(i+2)%5) for i in range(5)}
D={edge(i,j) for i,j in rings}; M={(i,5+i) for i in range(5)}
assert not D&M
P=D|M
mult=Counter(P);mult.update(D)
assert all(sum(m for (i,j),m in mult.items() if x in (i,j))==5 for x in V)
assert min(sum(m for (i,j),m in mult.items() if (i in S)!=(j in S))
   for r in range(1,6) for S in map(set,combinations(V,r)))==5

def paths(U,x,y):
    if not U:
        if x==y:yield (x,)
        return
    if x==y:return
    for z in sorted(U):
        if edge(x,z) in P:
            for Q in paths(U-{z},z,y):yield (x,)+Q

def cycles(W,x):
    return [p for y in (set(W)-{x}) if edge(x,y) in P for p in paths(set(W)-{x},x,y)]
assert not cycles(V,0)
for x in V:
    W=set(V)-{x}
    assert cycles(W,min(W))
v,a,b,t=0,1,4,5
route=next(paths(set(V)-{v,b,a},a,t))
assert set(route)==set(V)-{v,b} and len(route)==8
print('5-edge cut bound; no Petersen Hamilton cycle; 10 hypohamiltonian witnesses')
print('v, omitted port neighbor a, double singleton neighbor b, matching t:',v,a,b,t)
print('eight-vertex complementary path:',route)
