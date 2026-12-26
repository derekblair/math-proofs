from itertools import product
from pathlib import Path
from collections import Counter
def chi(x,y):return 1-2*((x&y).bit_count()%2)
def H(f):return [sum(v*chi(x,y)for x,v in enumerate(f))for y in range(len(f))]
def sig(t):
 if t in (6,-2,-10,-18):return 1
 if -t in (6,-2,-10,-18):return -1
 return 0
rows=Path('w136-m23-min7-r4-u80-k20-peak-2353.rows').read_text().splitlines()
cnt=Counter()
for row in rows:
 z,h,nk,nv,*data=map(int,row.split()[1:]);F=data[:16];A=data[16:];assert (nk,nv)==(6,9) and A[0]==-48
 d=chi(1,h)
 C=[x for x in range(16)if chi(x,z)==d and F[x]==-1]
 S=[y for y in range(16)if y<(y^z)]
 for counts in product(range(7),repeat=len(C)):
  if sum(counts)!=6:continue
  xr=0
  for x,n in zip(C,counts):
   if n&1:xr^=x
  if xr:continue
  K=[0]*16
  for x,n in zip(C,counts):K[x]=-n
  U=H(K);opts=[]
  for y in S:
   Q=[]
   for v in range(-12,13,4):
    if y==0 and v!=-4:continue
    T=U[y]+v;s=sig(A[y]-3*T)
    if not s or s*T%8!=6:continue
    if sig(A[y^z]-3*d*(U[y]-v))==d*s:Q.append(v)
   opts.append(Q)
   if not Q:break
  if len(opts)!=8 or any(not Q for Q in opts):continue
  cnt['menus']+=1
  for vs in product(*opts):
   W=[0]*16
   for y,v in zip(S,vs):W[y]=v;W[y^z]=-d*v
   W=H(W)
   if any(t%16 for t in W):continue
   V=[t//16 for t in W]
   if sum(map(abs,V))!=14 or any(t and (t*f<=0 or abs(t)>8 or chi(x,z)==d)for x,(t,f)in enumerate(zip(V,F))):continue
   xr=0
   for x,t in enumerate(V):
    if t&1:xr^=x
   if xr:continue
   print('chart',z,h,*F,*A,*K,*V);cnt['rows']+=1
print('terminal',len(rows),dict(cnt),file=__import__('sys').stderr)
