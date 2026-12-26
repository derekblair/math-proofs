"""Exact projected completion for the 13-singleton homogeneous digit profile."""
from itertools import combinations,product
from functools import cache
from collections import Counter
import numpy as np
A=(0,2,3,4,5,6,7,8,9,16,17,24,25)
def ch(x):return 1-2*(x.bit_count()&1)
H=np.array([[ch(x&y) for x in range(32)]for y in range(32)],dtype=np.int16)
J=np.array([[ch(x&y) for x in range(4)]for y in range(4)],dtype=np.int16)
WA=H[:,A].sum(axis=1)
@cache
def bank(k):
 P=np.array(list(combinations(range(32),k)),dtype=np.int16)
 return P,H[:,P].sum(axis=2).T.astype(np.int16)
def plans(w,p):
 T=tuple((u-w)//2 for u in (-7,1,9))
 out=[]
 for R in product(T,repeat=4):
  a=J@R
  if np.any(a%4) or a[0]!=4*p:continue
  out.append(tuple(map(int,a[1:]//4)))
 return out
C=Counter();D=[]
# Permutations of the three nonzero quotient bins act transitively
# on the three versions of the mass-(0,2,4,4) case.
for n0,P0,n in [(0,(),(2,4,4))]+[(1,(x,),(3,3,3))for x in range(32) if x not in A]:
 C['fixed shadows']+=1
 B=[bank(k) for k in n]
 W0=H[:,P0].sum(axis=1)
 M=[plans(WA[y],W0[y]) for y in range(1,32)]
 if not all(M):continue
 live=[]
 for j,(points,W) in enumerate(B):
  good=np.ones(len(W),dtype=bool)
  for y,L in enumerate(M,1):
   good &= np.isin(W[:,y],sorted({a[j] for a in L}))
  live.append((points[good],W[good]))
 C['nonempty individual supplies']+=all(len(x[0]) for x in live)
 if not all(len(x[0]) for x in live):continue
 print(len(live[0][0]),len(live[1][0]),len(live[2][0]),n0,*(P0 if P0 else (0,)))
 print(*WA)
 print(*W0)
 for pts,V in live:
  for p,W in zip(pts,V):print(len(p),*p,*W)
for k,v in sorted(C.items()):print(k,v,file=__import__('sys').stderr)
print(0,0,0,0,0)
