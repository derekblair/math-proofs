#!/usr/bin/env python3
from itertools import combinations
L=(0,2,1,3);R=(0,3,1,2)
def f(t,k):
 if isinstance(t,int):return {tuple(int(i==t) for i in range(k))}
 X,Y=[f(a,k) for a in t]
 return {tuple(A[c]^B[d] for c,d in zip(x,y)) for A,B in ((L,R),(R,L)) for x in X for y in Y}
def pure(X):
 k=len(next(iter(X)))
 return any(all({tuple(c^(a if i in (j,h) else 0) for i,c in enumerate(x)) for x in X}==X
                for a in (1,2)) for j,h in combinations(range(k),2))
T=(((((2,0),3),((3,2),0)),1),1)
Q=((T,4),4)
F=(Q,5)
for t,k,n,d in [(T,4,36,4),(Q,5,108,5),(F,6,216,5)]:
 X=f(t,k)
 assert all(any(x[i] for x in X) for i in range(k))
 assert sum(any(x[i]==0 for x in X) for i in range(k))==d
 assert len(X)==n and not pure(X)
 print(k,'marks; width',n,'dirty',d,'K-free')
