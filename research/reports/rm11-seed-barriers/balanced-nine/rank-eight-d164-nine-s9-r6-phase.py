from itertools import combinations,product
from collections import Counter
P={12,-4,-20,-36}
def H(v):
 a=list(v);d=1
 while d<len(v):
  for i in range(len(v)):
   if not i&d:a[i],a[i|d]=a[i]+a[i|d],a[i]-a[i|d]
  d*=2
 return a
def deg(bits):
 a=bits[:]
 for j in range(6):
  for x in range(64):
   if x>>j&1:a[x]^=a[x^(1<<j)]
 return max((x.bit_count() for x,p in enumerate(a) if p),default=0)
C=Counter()
for x,y in combinations([i for i in range(64) if i.bit_count()>1],2):
 for f,g in product((1,-1),repeat=2):
  v=[0]*64
  for i in (0,1,2,4,8,16,32):v[i]=1
  v[x],v[y]=f,g
  a=[(t+1)%3-1 for t in H(v)]
  w=2*sum(t!=0 for t in a)
  if w%4==0:continue # correction XOR zero otherwise
  for k in (6,8):
   # A=0 on absent half; active half has opposite parity of n.
   nz=0 if k==6 else 1
   na=1^nz
   B=H(a);q=[]
   for b in B:
    signs={s^((n>>1)&1) for n in range(na,k+1,2) for s in (0,1)
           if (-1)**s*(4*b-6*(k-2*n)) in P}
    if not signs:break
    q.append(next(iter(signs)) if len(signs)==1 else -1)
   if len(q)!=64:continue
   C[(k,w,deg(q) if -1 not in q else 'ambiguous')]+=1
print(C)
assert C=={(6,78,0):210,(6,78,1):315,(8,66,1):161,
           (8,78,0):210,(8,78,1):840,(8,90,1):1365}
