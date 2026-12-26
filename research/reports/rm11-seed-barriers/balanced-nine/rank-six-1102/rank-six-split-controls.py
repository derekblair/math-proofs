from random import Random
from collections import Counter
from itertools import product
rng=Random(8960)
def chi(x,y):return ((x&y).bit_count()&1)
def rank(rows,n):
 R=[0]*n
 for row in rows:
  while row:
   j=row.bit_length()-1
   if R[j]:row^=R[j]
   else:R[j]=row;break
 return sum(bool(x) for x in R)
parity=0
for k in (8,10,12):
 for xormode in (0,64):
  n=0
  while n<320:
   X=rng.sample(range(128), k-1)
   x=xormode
   for z in X:x^=z
   if x in X:continue
   X.append(x)
   neg=rng.getrandbits(k)
   p=((k-2)//2)%2
   if neg.bit_count()%2!=(p^(xormode==64)):neg^=1
   for y in range(128):
    N=sum(chi(i,y)^(neg>>j&1) for j,i in enumerate(X))
    assert N%2==p^int(xormode==64 and y<64)
    parity+=1
   n+=1
restricted=0
for t in range(1000):
 Q=[[rng.randrange(2) for _ in range(i)] for i in range(7)]
 B=[sum(Q[max(i,j)][min(i,j)]<<j for j in range(7) if j!=i) for i in range(7)]
 if rank(B,7)!=6:continue
 assert rank([x&63 for x in B[:6]],6)>=4
 restricted+=1
split=0
for r in range(1,128):
 Y=[y for y in range(128) if y<(y^r)]
 assert len(Y)==64
 for y in Y:
  assert ((y>>6)==((y^r)>>6))==(r<64)
  split+=1
 if r<64:assert Counter(y>>6 for y in Y)=={0:32,1:32}
print('direct signed correction parity checks',parity)
print('rank-six restrictions of random alternating forms',restricted)
print('exact radical-pair half checks',split)
