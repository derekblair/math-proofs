"""Use exact low profile rows, then add vertices of four safe relaxed boxes."""
from itertools import product
import sys
K=(5,6,7,9,10,11,12,13,14,15,17)
bad={8,16,32}
for line in open(sys.argv[1]):print(line,end='')
expected={13:48,14:59,15:77,17:48}
for c in (13,14,15,17):
 caps=[]
 for a in K:
  u=min([c]+[c*(r-1)//r for r in range(1,c)
    if 2+r*(a-2) in bad or c+2+r*(a-4) in bad])
  if c*(a-3) in bad:u=min(u,c-1)
  caps.append(u)
 q=set()
 for j in range(len(K)):
  for p in product(*[(0,u) if u and i!=j else (0,) for i,u in enumerate(caps)]):
   r=c-sum(p)
   if 0<=r<=caps[j]:q.add(p[:j]+(r,)+p[j+1:])
 assert len(q)==expected[c]
 print(c,'centered coarse box',len(q))
 for row in sorted(q):print(' '.join(str(k)for k,n in zip(K,row) for _ in range(n))+': 1')
