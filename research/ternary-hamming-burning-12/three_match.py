#!/usr/bin/env python3
"""Independent exact DP in matches (not saturated distances)."""
from math import comb
from itertools import product
from collections import defaultdict
P=[(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2)]
def comps(n,k):
 if k==1:
  yield (n,)
 else:
  for i in range(n+1):
   for t in comps(n-i,k-1):
    yield (i,*t)
def count(p):
 a={(0,0,0):1}
 for k,n in enumerate(p):
  steps=[tuple(int(x==j) for x in P[k]) for j in (0,1,2)]
  for _ in range(n):
   b=defaultdict(int)
   for (i,j,l),w in a.items():
    for x,y,z in steps:
     if i+x<=3 and j+y<=4 and l+z<=5:
      b[i+x,j+y,l+z]+=w
   a=b
 return sum(a.values())
v=[sum(comb(12,j)*2**j for j in range(r+1)) for r in range(9)]
assert sum(v[:6])==47646 and sum(v[:5])==12333
rows=[]
for p in comps(12,5):
 x=count(p)
 if x<=sum(v[:6]):rows.append((p,x))
want=[
((0,0,0,0,12),27720),((0,0,0,1,11),34650),((0,0,0,2,10),41370),((0,0,0,3,9),46914),
((0,0,1,0,11),36960),((0,0,1,1,10),43890),((0,0,2,0,10),45150),
((0,1,0,0,11),39270),((0,1,0,1,10),46200)]
assert rows==want
print('1820 ternary triple profiles; independent match-DP survivors exactly:')
for p,x in rows:print(*p,':',x)
