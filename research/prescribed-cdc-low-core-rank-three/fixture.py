#!/usr/bin/env python3
"""Exact robust B=1 counterexample to a rank-four arm guarantee."""
from functools import cache
from itertools import product
from geometry import witnesses
@cache
def cut(t,s):
 if isinstance(t,int):
  q=(s>>t)&1;return q,1-q
 a,b=map(lambda t:cut(t,s),t)
 return tuple(min(a[i]+b[i],1+a[1-i]+b[1-i])for i in (0,1))
def comb(z):
 if len(z)==1:return z[0]
 return z[0],comb(z[1:])
def rank(t):
 k=0
 for paths in witnesses(t):
  B={}
  for a,b in paths:
   x=(1<<a)^(1<<b)
   while x:
    i=x.bit_length()
    if i not in B:
     B[i]=x;break
    x^=B[i]
  k=max(k,len(B))
 return k
@cache
def flux(t,s):
 if isinstance(t,int):return {s<<(2*t)}
 a,b=t
 u,v=[c for c in (1,2,3) if c!=s]
 return {p^q for x,y in ((u,v),(v,u)) for p in flux(a,x) for q in flux(b,y)}
A=(0,0,1,1,3,2,2,4,5);B=(3,4,5,0,1,2)
T=[comb(A),comb(A),comb(tuple(B[i]for i in A))]
C=[min(sum(cut(t,s)[i]for t in T)for i in (0,1)) for s in range(1,63)]
assert min(C)==4
# Each off-root vertex has a monochromatic or singleton side arm, so
# the full-side core branches only at the three-arm central vertex.
for t in T:
 q=t
 while not isinstance(q,int): assert isinstance(q[0],int); q=q[1]
R=[rank(t) for t in T]
assert R==[3]*3
F,G,H=[flux(t,i)for i,t in enumerate(T,1)]
contacts=sum(a^b in H for a,b in product(F,G))
assert contacts>0
print('full-comb rank maxima:',R,'minimum cut:',min(C),'profile widths:',list(map(len,(F,G,H))),'balance contacts:',contacts)
