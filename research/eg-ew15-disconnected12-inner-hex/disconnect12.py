from itertools import product
A={3:(3,),4:(1,2),5:(1,2,5),6:(1,3,4,6),7:(2,3,4,5,7)}
def choices(k,b):
 if k==0:
  if b==0:yield ()
  return
 for a in range(1,b+1):
  for x in choices(k-1,b-a):yield (a,)+x
def canon(R,J,S):
 n=len(R)
 V=tuple(zip(R,J,S))
 W=tuple((R[-i],J[(-i-1)%n],S[(-i-1)%n]) for i in range(n))
 return min((V+V)[i:i+n] for V in (V,W) for i in range(n))
for f in (9,10,11,12):
 h={}
 for k in (2,3):
  for R in product(range(1,7),repeat=k):
   for J in product(A,repeat=k):
    if sum(R)+sum(J)!=f:continue
    for S in product(*(tuple(s*a for a in A[j] for s in (-1,1)) for j in J)):
     if (sum(R)+sum(S))%15:continue
     u=0; pos=[]
     for r,d in zip(R,S):
      pos.append(tuple((u+j)%15 for j in range(r+1)))
      u=(u+r+d)%15
     if len(set(x for w in pos for x in w))!=sum(r+1 for r in R):continue
     key=canon(R,J,S)
     h[key]=pos
 print(f,len(h))
 for w,pos in sorted(h.items()):print(' ',w,pos)
