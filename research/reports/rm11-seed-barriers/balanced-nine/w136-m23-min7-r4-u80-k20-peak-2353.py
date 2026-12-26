from itertools import combinations,product
from collections import Counter
def c(x,y):return 1-2*((x&y).bit_count()%2)
def H(f):return [sum(v*c(x,y)for x,v in enumerate(f))for y in range(len(f))]
P=(6,-2,-10,-18);N=16;H0={0,1,2,4,8};summ=Counter();out=[]
for u,v in combinations(sorted(set(range(N))-H0),2):
 for U,V in product((-1,1),repeat=2):
  W=[int(x in H0)+U*int(x==u)+V*int(x==v)for x in range(N)]
  F=[(t+10)%3-1 for t in H(W)]
  if sum(bool(x)for x in F)!=10:continue
  A=[8*t for t in H(F)];M=max(range(N),key=lambda x:abs(A[x]));F=[t*c(M,x)for x,t in enumerate(F)];A=[A[y^M]for y in range(N)]
  signs=Counter(F);summ[A[0],tuple(sorted(Counter(A).items()))]+=1
  for z,h,NK,NV in product(range(1,N),(0,1),range(7),range(15)):
   d=c(1,h);u0=6-2*NK;v0=14-2*NV;t=u0+v0; b=A[0]-3*t
   s=1 if b in P else -1 if -b in P else 0
   if not s or ((s*t)&7)!=6:continue
   if s*(d*A[z]-3*(u0-v0)) not in P:continue
   K=Counter({i:8*sum(x==i and c(j,z)==d for j,x in enumerate(F))for i in (-1,0,1)})
   V=Counter({i:8*sum(x==i and c(j,z)!=d for j,x in enumerate(F))for i in (-1,0,1)})
   if V[0]-14<16 or NK>K[-1] or 6-NK>K[1] or NV>V[-1] or 14-NV>V[1]:continue
   out.append((tuple(F),tuple(A),z,h,NK,NV))
print('charts peaks',summ)
print('raw',len(out),'distinct',len(set(out)),'counts',Counter((A[0],z,h,nk,nv)for f,A,z,h,nk,nv in set(out)))
from pathlib import Path
Path('w136-m23-min7-r4-u80-k20-peak-2353.rows').write_text(''.join('chart '+' '.join(map(str,[z,h,nk,nv,*f,*A]))+'\n' for f,A,z,h,nk,nv in sorted(set(out))))
