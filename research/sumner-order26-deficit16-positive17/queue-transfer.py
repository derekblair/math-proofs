#!/usr/bin/env python3
"""Same-order deficit-15 positive transfer: only certified capacities and host49 low cases."""
from math import comb
C={1:1,2:2,3:4,4:6,5:8,6:10,7:12,8:14,9:16,10:18,11:21,12:22,13:24,14:26,15:28,16:31,17:41}
def parts(t,m=1):
 if not t:
  yield ()
 else:
  for x in range(m,t+1):
   for p in parts(t-x,x):yield (x,)+p
def need(P):
 total=ans=0
 for b in sorted(P,reverse=True):
  ans=max(ans,total+C[b]);total+=b
 return ans
state={
 9:{10},10:{11},11:{11,12},12:{11,12,13},13:{12,13,14},
 14:{13,14,15},15:{13,14,15,16},16:{14,15,16,17}}
for d in (9,10):
 N=0; B=[]
 for e in range(1,25-d):
  for P0 in parts(e):
   if len(P0)>d:continue
   N+=1
   P=tuple(a+1 for a in P0)
   D=d+e
   if need(P)<=D:continue
   b=P[-1];ep=D-8
   assert D>=11 and b<=16 and b in state[ep]
   assert need(P[:-1])<=6 and D-b>=8
   B.append((ep,P))
 expect={
 9:[(11,(11,)),(12,(2,11)),(12,(12,)),(13,(2,12)),(13,(13,)),(14,(2,13)),(14,(14,)),
 (15,(2,2,13)),(15,(2,14)),(15,(3,13)),(15,(15,)),(16,(2,2,14)),(16,(2,15)),(16,(3,14)),(16,(16,))],
 10:[(12,(11,)),(13,(12,)),(14,(13,)),(15,(2,13)),(15,(14,)),(16,(2,14)),(16,(15,))]}[d]
 assert B==expect and N==(638 if d==9 else 493)
 print(d,N,len(B),B)
for r,cap in ((15,26),(14,24),(16,28)):
 W=[]
 for P0 in parts(r-1):
  P=(1,)+P0
  beta=need(P)
  assert beta<=cap
  if beta>26:W.append(P)
 assert W==([(1,15)] if r==16 else [])
 print('outward',r,'beta max',cap,'greater than 26',W)
assert 1051052388+4485520892==5536573280
print('D16-N26-AND-D17-POSITIVE-TRANSFER-EXACT')
