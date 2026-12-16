#!/usr/bin/env python3
from itertools import product
L=(0,2,1,3);R=(0,3,1,2)
S=[frozenset([tuple(int(j==i) for j in range(3))]) for i in range(3)]
A=set(S)
for X in S:
 for Y in S:
  Z=frozenset(tuple(a[x]^b[y] for x,y in zip(p,q)) for p,q in product(X,Y)
              for a,b in ((L,R),(R,L)))
  if Z not in A:A.add(Z);S.append(Z)
assert len(S)==83
m=min(len(X) for X in S if all(any(p[j] for p in X) for j in range(3)))
assert m==4
print('unrestricted proper-three minimum width 4, includes pure profiles')
