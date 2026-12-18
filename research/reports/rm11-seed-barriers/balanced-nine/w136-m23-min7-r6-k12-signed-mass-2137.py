from collections import defaultdict
from itertools import product
from math import comb
from functools import lru_cache
from pathlib import Path
def K(n,w,d):
 return sum((-1)**i*comb(w,i)*comb(n-w,d-i) for i in range(max(0,d-n+w),min(w,d)+1))
A=(-54,18,18,-6,-6,2,2);P={6,-2,-10,-18}
k=12
@lru_cache(None)
def states(j,S):
 D=[(t,t*t,t*(1 if A[j]-3*t in P else -1)) for t in range(-k,k+1,4) if A[j]-3*t in P or -(A[j]-3*t) in P]
 n=comb(6,j);lo=min(d[0]for d in D);hi=max(d[0]for d in D)
 if not n*lo<=S<=n*hi:return ()
 W={(0,0,0)}
 for i in range(n):
  W={(u+t,e+tt,b+s) for u,e,b in W for t,tt,s in D if u+t+(n-i-1)*lo<=S<=u+t+(n-i-1)*hi}
 return tuple(sorted((e,b)for u,e,b in W if u==S))
for w in (20,23):
 hit=defaultdict(set)
 for a,b,c in product(range(13),repeat=3):
  d=12-a-b-c
  if d<0 or a+d>w-12:continue
  if d>2*comb(6,5):continue
  N=(0,0,a,b,c,d,0)
  D=[states(j,-sum(N[i]*K(6,i,j) for i in range(7))) for j in range(7)]
  if not all(D):continue
  W={(0,0)}
  for Q in D:W={(e+u,b+v)for e,b in W for u,v in Q if e+u<=128*k-64*4}
  for e,s in W:
   n6,rem=divmod(128*k-64*4-e,32)
   if rem or not 0<=n6<=64:continue
   B,rem=divmod(s-128+8*n6,16)
   if rem or not 0<=B<=k:continue
   double,rem=divmod(e-64*k,128)
   if rem or not 0<=double<=4:continue
   hit[N].add((B,double,n6))
 print(w,len(hit),sorted({B for S in hit.values() for B,d,n in S}),flush=True)
 for n,S in sorted(hit.items()):print(n,sorted(S),flush=True)
