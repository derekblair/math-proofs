#!/usr/bin/env python3
from itertools import combinations, product
for n in range(1,7):
 pairs=list(combinations(range(n),2))
 opt=[]
 for side in combinations(range(n),4):
  opt.append(sum(1<<j for j,(u,v) in enumerate(pairs) if u in side and v in side))
 monochrom=[]
 for c in product(range(3),repeat=n):
  if c[0]: continue
  monochrom.append(sum(1<<j for j,(u,v) in enumerate(pairs) if c[u]==c[v]))
 seen=0
 for mask in range(1<<len(pairs)):
  if any(mask&p==p for p in opt): continue
  d=[0]*n
  for j,(u,v) in enumerate(pairs):
   if mask>>j&1: d[u]+=1; d[v]+=1
  if max(d)>4: continue
  seen+=1
  assert any(not mask&m for m in monochrom), (n,mask,d)
 print(n,seen)
