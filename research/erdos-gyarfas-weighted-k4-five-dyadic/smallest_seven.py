#!/usr/bin/env python3
"""Minimum-total-weight seven-sheet cyclic negative instance, exact bounded replay."""
from itertools import product
from verify_five_seven import W,Z,dot,dy,cyclic_spectrum,C,ES

# One actual edge-use necklace per available cycle type, obtained by DFS;
# degree seven permits a deck translation of a minimum-base root to sheet zero.
def compact_types(g):
 p=7;G=[[]for _ in range(4*p)]
 for j,((u,v),z) in enumerate(zip(ES,(0,0,0)+g)):
  for i in range(p):
   a,b=u*p+i,v*p+(i+z)%p
   G[a].append((b,j));G[b].append((a,j))
 V=[0]*6;R=set()
 def rec(u,r,U,k):
  for v,j in G[u]:
   if v==r and k>=3:
    V[j]+=1;R.add(tuple(V));V[j]-=1
   elif v//p>=r//p and not (U>>v)&1:
    V[j]+=1;rec(v,r,U|1<<v,k+1);V[j]-=1
 for r in range(0,4*p,p):rec(r,r,1<<r,1)
 return R

def verify():
 gains=[z for z in product(range(7),repeat=3) if next((t for t in z if t),0)==1]
 memo={}
 examined=0;wcount=0;tests=0
 for total in range(6,37):
  for a in range(1,total-4):
   for b in range(1,total-a-3):
    for c in range(1,total-a-b-2):
     T=total-a-b-c
     for d in range(1,T-1):
      for e in range(1,T-d):
       f=T-d-e
       examined+=1
       P=(a+b+d,a+c+e,b+c+f,d+e+f,a+d+f+c,a+e+f+b,b+d+e+c)
       inds=[i for i,u in enumerate(P)if dy(u)]
       if len(inds)<5:continue
       wcount+=1
       w=(a,b,c,d,e,f)
       for g in gains:
        if any(not dot(Z[i][3:],g)%7 for i in inds):continue
        tests+=1
        if g not in memo:memo[g]=compact_types(g)
        if not any(dy(dot(x,w))for x in memo[g]):
         v=cyclic_spectrum(w,g,7)
         assert not any(map(dy,v))
         return total,w,g,examined,wcount,tests
if __name__=="__main__":
 result=verify()
 assert result==(36,(1,1,2,2,1,29),(1,1,3),1623687,655,16502),result
 print(result)
