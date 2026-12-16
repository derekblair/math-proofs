#!/usr/bin/env python3
"""Literal grouped-load control, independent of the packed recurrence."""
from functools import cache
from random import Random
from itertools import product
RNG=Random(375)
L=(0,2,1,3);R=(0,3,1,2)
def leaf(j):return frozenset([tuple(int(i==j) for i in range(6))])
def fork(X,Y):
 return frozenset(tuple(c[a]^d[b] for a,b in zip(x,y)) for c,d in ((L,R),(R,L)) for x,y in product(X,Y))
@cache
def exact(t):
 if isinstance(t,int):return leaf(t)
 return fork(*(exact(u) for u in t))
def proj(S,l):
 D=set();E=set()
 for x in S:
  p=sum((a>>1)<<i for i,a in enumerate(x[:5]))
  v=sum((a&1)<<i for i,a in enumerate(x[:5]))
  D.add((p,(v&l).bit_count()&1))
  E.add((v,(p&l).bit_count()&1))
 return D,E
def joint(A,B,l):
 D,E=A;J,K=B
 def flip(X):return {(w,b^((w&l).bit_count()&1)) for w,b in X}
 def plus(X,Y):return {(w^u,b^a) for (w,b),(u,a) in product(X,Y)}
 d=plus(E,flip(K));return d|flip(d),plus(D,flip(K))|plus(J,flip(E))
def tree(n):
 if n==1:return RNG.randrange(6)
 k=RNG.randrange(1,n)
 return tree(k),tree(n-k)
N=0
for j in range(64):
 X=exact(tree(RNG.randrange(1,6)))
 Y=exact(tree(RNG.randrange(1,6)))
 Z=fork(X,Y)
 for l in range(1,32):
  assert joint(proj(X,l),proj(Y,l),l)==proj(Z,l);N+=1
print(N,'direct conditional projection checks')
