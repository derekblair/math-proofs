#!/usr/bin/env python3
from itertools import product
L=(0,2,1,3);R=(0,3,1,2)
S=[frozenset({tuple(int(j==i)for j in range(3))}) for i in range(3)]
T=dict(zip(S,range(3)))
def fork(a,b):
    return frozenset(tuple(x[y]^z[w] for y,w in zip(u,v))
              for x,z in ((L,R),(R,L)) for u,v in product(a,b))
def pure(f):
    return any(all(tuple(x^(a if k in (i,j) else 0) for k,x in enumerate(w)) in f
                   for a in (1,2) for w in f) for i,j in [(0,1),(0,2),(1,2)])
for i,a in enumerate(S):
    for b in S[:i+1]:
        f=fork(a,b)
        if f not in T:T[f]=(T[a],T[b]);S.append(f)
A=[f for f in S if all(any(z[j] for z in f) for j in range(3)) and
    sum(any(z[j]==0 for z in f) for j in range(3))>=2]
B=min(A,key=len)
assert len(S)==83 and len(B)==8 and pure(B)
print("all 83 unrestricted support3 profiles: min width with >=2 dirty is 8, periodic literal", T[B])
