#!/usr/bin/env python3
from itertools import combinations_with_replacement
from collections import Counter
import sys

A=[0,1,2,4,8,16,32,64,57,86,115,124]
F=[(1<<i)|(1<<j) for i,j in combinations_with_replacement(range(7),2)]
C=[sum(1<<i for i,t in enumerate(F) if d&t==t) for d in range(128)]
Q=[sum((x&d).bit_count()%2 for x in A) for d in range(128)]
for line in open(sys.argv[1]):
 X=list(map(int,line.split()))
 D={X[0]^x for x in X}
 E={}; choices=[]
 for d in range(1,128):
  floor=9 if d in D else 12
  B=[b for b in range(0,20,2) if min(Q[d]+b,Q[d]+19-b,31-Q[d]-b,12-Q[d]+b)>=floor]
  assert B
  V=[max(((19-2*b)**2 for b in B if b//2%2==k),default=-1) for k in (0,1)]
  choices.append(V)
  if min(V)>=0:continue
  u,h=C[d],int(V[1]>=0)
  while u:
   i=u.bit_length()-1
   if i not in E:E[i]=(u,h);break
   a,b=E[i];u^=a;h^=b
  if not u:assert not h
 R=sorted(E.items())
 free=((1<<28)-1)^sum(1<<i for i,_ in R)
 c=free;caps=Counter()
 while True:
  u=c
  for i,(m,b) in R:u|=((m&u).bit_count()%2^b)<<i
  cap=361+sum(V[(t&u).bit_count()%2] for V,t in zip(choices,C[1:]))
  caps[cap]+=1
  if not c:break
  c=(c-1)&free
 print(' '.join(map(str,X)),sum(caps.values()),max(caps),sum(v for cap,v in caps.items() if cap>=2432))
