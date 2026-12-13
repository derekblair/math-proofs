from collections import Counter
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
     if i+x<=5 and j+y<=6 and l+z<=7:
      b[i+x,j+y,l+z]+=w
   a=b
 return sum(a.values())

v=[sum(comb(18,j)*2**j for j in range(r+1)) for r in range(11)]
rows=[]
for p in comps(18,5):
 x=count(p)
 if x<=sum(v[:10]):rows.append((p,x))
print('profiles',len(list(comps(18,5))),'survivors',len(rows),'dist-type histogram',Counter(p[4] for p,x in rows),'tails',sum(v[:10]),sum(v[:9]),sum(v[:8]))
print('smallest first3 leftovers',sorted(rows,key=lambda z:z[1])[:8])
import json
open('H18-TRIPLES.json','w').write(json.dumps(rows))
