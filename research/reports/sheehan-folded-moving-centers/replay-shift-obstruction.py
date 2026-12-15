from itertools import permutations
from collections import Counter
def cover(p,S):
 n=len(p);I={p[i] for i in S}
 cuts=[]
 for T in (S,I):
  C=set();k=0
  while k<n:
   if k not in T:k+=1;continue
   if k+1 not in T:return False
   C.add(k);k+=2
  cuts.append(C)
 F=list(range(2*n))
 def find(i):
  while F[i]!=i:i=F[i]
  return i
 def edge(i,j):
  u,v=find(i),find(j)
  if u==v:return False
  F[u]=v;return True
 for a in range(2):
  for i in range(n-1):
   if i not in cuts[a] and not edge(a*n+i,a*n+i+1):return False
 for i in S:
  if not edge(i,n+p[i]):return False
 return find(0)!=find(n)
from random import Random
cases=0
for n in range(10,102,2):
 for delta in (2,-2):
  p=[(i+delta)%n for i in range(n)]
  for x in range(n-2):
   y=x+2;Q=[];z=y
   while z!=x:Q.append(z);z=p[z]
   S=set(Q)|{x+1}|{z+1 for z in Q if z<x}|{z-1 for z in Q if z>y}
   assert not cover(p,S),(n,delta,x,sorted(S))
   cases+=1
  assert cover(p,{0,1,n-2,n-1} if delta==2 else {0,1,2,3})
print('validated',cases,'min-gap mask failures across both shifts, plus',2*len(range(10,102,2)),'usable alternatives')
