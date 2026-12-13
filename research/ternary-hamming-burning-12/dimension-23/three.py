from collections import Counter
#!/usr/bin/env python3
"""Independent exact DP in matches (not saturated distances)."""
from math import comb
import sys
N=int(sys.argv[1])
assert N in (23,24)
K=(2*N)//3-3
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
     if i+x<=7 and j+y<=8 and l+z<=9:
      b[i+x,j+y,l+z]+=w
   a=b
 return sum(a.values())

v=[sum(comb(N,j)*2**j for j in range(r+1)) for r in range(K+1)]
rows=[]
for p in comps(N,5):
 x=count(p)
 if x<=sum(v[:K+1]):rows.append((p,x))
print('profiles',len(list(comps(N,5))),'survivors',len(rows),'dist-type histogram',Counter(p[4] for p,x in rows),'tails',sum(v[:K+1]),sum(v[:K]),sum(v[:K-1]))
print('smallest first3 leftovers',sorted(rows,key=lambda z:z[1])[:8])
import json
open(f'H{N}-TRIPLES.json','w').write(json.dumps(rows))
