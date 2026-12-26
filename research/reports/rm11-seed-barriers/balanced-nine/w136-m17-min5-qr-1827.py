from collections import Counter
from pathlib import Path
from itertools import product
def H(a):
 a=list(a)
 for d in (1,2,4,8,16,32,64,128):
  for x in range(256):
   if not x&d:a[x],a[x^d]=a[x]+a[x^d],a[x]-a[x^d]
 return a
p=sum(1<<i for i in (9,6,5,4,3,0))
rows=[p<<i for i in range(8)]
E=[sum(((r>>j)&1)<<i for i,r in enumerate(rows)) for j in range(17)]
assert len(set(E))==17 and all(E)
assert Counter(sum((x&j).bit_count()&1 for x in E) for j in range(256))=={0:1,6:68,8:85,10:68,12:34}
A=[];span={0}
for x in E:
 t=x|256
 if t not in span:A.append(x);span|={v^t for v in span}
assert len(A)==9
K=[x for x in E if x not in A]
S=Counter()
for flags in product((-1,1),repeat=len(K)):
 v=[0]*256
 for x in A:v[x]=1
 for x,f in zip(K,flags):v[x]=f
 w=sum(u%3==0 for u in H(v))
 S[w]+=1
assert sum(S.values())==256
print('all normalized QR signings',sorted(S.items()))
