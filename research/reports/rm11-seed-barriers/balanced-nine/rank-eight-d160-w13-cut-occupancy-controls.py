from collections import Counter
from random import Random
rng=Random(930753)
Z=0
for s in (9,10):
 for _ in range(600):
  S=rng.sample(range(128),s)
  T=set(rng.sample(range(128),27-s))
  for e in rng.sample(range(1,128),12):
   A=sum((e&x).bit_count()%2 for x in S)
   B=sum((e&x).bit_count()%2 for x in T)
   u=s-2*A
   v=27-s-2*B
   # Both signed sums are the two actual extension cut imbalances.
   assert u+v==27-2*(A+B)
   assert u-v==27-2*(A+27-s-B)
   assert max(abs(u+v),abs(u-v))==abs(u)+abs(v)
   if abs(u)+abs(v)>9 or abs(u)<5:continue
   r=rng.choice([i for i in range(1,128) if ((i&e).bit_count()&1)==0])
   masks=[(0,0),(0,0)]
   for y in range(128):
    if y>=(y^r):continue
    J=int(y in T)+int((y^r) in T)
    low=rng.randrange(J+1); high=rng.randrange(J,3)
    f=(e&y).bit_count()%2
    a,b=masks[f]; masks[f]=(a+low,b+high)
   lo=(27-s-9+abs(u)+1)//2
   for a,b in masks:assert a<=27-s-lo and b>=lo
   Z+=1
print('exact extension identities',2*600*12,'nonvacuous interval cases',Z)
