#!/usr/bin/env python3
"""Exact 31-point min-cut-12 opposite-side reconstruction."""
from collections import Counter
from itertools import combinations
import quad31 as Q
W=[[Q.sign(x&y) for y in range(128)] for x in range(128)]
C=Counter()
for q in Q.candidates():
 C['quadratics']+=1
 V=[19]+[-1 if (m&q).bit_count()&1 else 3 for m in Q.M[1:]]
 P=[i for i in range(1,128) if V[i]==-1 and Q.U[i]==0]
 N=[i for i in range(1,128) if V[i]==3 and abs(Q.U[i])<=2]
 E=128*19-sum(x*x for x in V)
 for t in range(len(P)+1):
  n=E//16-3*t
  if not (E>=0 and E%16==0 and 0<=n<=len(N)):continue
  C['profiles']+=1
  A=[sum(x*y for x,y in zip(V,row)) for row in W]
  for p in combinations(P,t):
   B=[a+8*sum(row[i] for i in p)-8*sum(row[i] for i in N) for a,row in zip(A,W)]
   for nsmall in combinations(N,len(N)-n):
    C['spectra']+=1
    F=[]
    for x,(b,row) in enumerate(zip(B,W)):
     h=b+8*sum(row[i] for i in nsmall)
     if h not in (0,128):break
     if h==128:F.append(x)
    else:
     assert len(F)==19
     V2=[sum(Q.sign(x&y) for x in F) for y in range(128)]
     assert all(abs(u)+abs(v)<=7 for u,v in zip(Q.U[1:],V2[1:]))
     C['witnesses']+=1;print('witness',F)
print('terminal',dict(C))
