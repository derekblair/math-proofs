from itertools import product,combinations
from collections import defaultdict,Counter
from pathlib import Path
import json
import numpy as np
from runpy import run_path
P=Path(__file__).resolve().parent
a=run_path(str(P/'rank-six-144-t4-scalar.py'))
U,V,q,pol,ch=(a[x] for x in ('U','V','q','pol','ch'))
Q=np.array([q(x) for x in range(64)])
C=np.array([[ch(pol(x,a)) for a in range(64)] for x in range(64)],dtype=np.int16)
Qshift=Q[np.arange(64)[None,:]^np.arange(64)[:,None]].astype(int)
sg=1-2*Q
M=np.full((2,16),100,dtype=int)
for (Q0,j),v in U.items():M[int(Q0),j]=min(a for a,*_ in v)
frame={0:[()]}
for r in range(1,6):
 best={}
 for D in frame[r-1]:
  H=[0]
  for x in D:H.extend(y^x for y in H[:])
  for x in range(1,64):
   if x not in H:
    B=D+(x,)
    best.setdefault(tuple(pol(y,z) for y,z in combinations(B,2)),B)
 frame[r]=list(best.values())
assert [len(frame[r]) for r in frame]==[1,1,2,8,63,868]
replay_banks={}
for w in (0,1,2):
 n=6-w
 for r in range(2,n):
  if (1<<r)<n:continue
  bank=defaultdict(set); profiles=0; trials=0
  for B in frame[r]:
   H=[0]
   for x in B:H.extend(y^x for y in H[:])
   base=(0,*B);extra=list(set(H)-set(base))
   for D in combinations(extra,n-r-1):
    S=base+D
    E=-sg[list(S)]
    for mark in combinations(range(n),w):
     W=E.copy()
     for x in mark:W[x]*=2
     Y=sg*(W@C[list(S)])-8
     if Y.min()<-14 or ((Y+8)%3!=0).sum()>42:continue
     lo=sum(min(k for k,*_ in V[y]) for y in Y)
     mp=next((m for m in range(18,43,4) if m>=lo),44)
     if mp>42:continue
     Z=[x for j,x in enumerate(S) if j not in mark]
     signs=np.array([(1,*s) for s in product((1,-1),repeat=len(Z)-1)])
     J=abs(signs@C[Z])
     A=M[Qshift[None,:,:],J[:,None,:]]
     costs=A.sum(axis=2)
     for j,c in zip(*np.where(costs<=88-2*mp)):
      typ=tuple(sorted((*k,n) for k,n in Counter(zip(map(int,Qshift[c]),map(int,Y),map(int,J[j]))).items()))
      for m in range(mp,43,4):
       if costs[j,c]<=88-2*m:bank[m].add((tuple(map(int,Y)),typ))
  out=defaultdict(set);passQ=Counter()
  for m,F in bank.items():
   target=88-2*m
   memo={}
   for Y,Cs in F:
    if Cs not in memo:
     D={(0,0):1}
     for Q0,y,j,cnt in Cs:
      X={(c,h,k) for c,h,*_ in U[Q0,j] for k,*_ in V[y]}
      for _ in range(cnt):
       L=defaultdict(int)
       for (c,h),v in D.items():
        for a,b,k in X:
         if c+a<=target:L[c+a,min(2,h+b)]|=(v<<k)&((2<<m)-1)
       D=L
     memo[Cs]=bool(D.get((target,2),0)>>m&1)
    if memo[Cs]:out[m].add(Y);passQ[m]+=1
  print(w,r,'prefix',[(m,len(B)) for m,B in sorted(bank.items())],
        'exact',[(m,len(B),passQ[m]) for m,B in sorted(out.items())],flush=True)
  for m,B in out.items():replay_banks[w,r,m]=B
assert {k:len(v) for k,v in replay_banks.items()}=={
    (0,3,26):6,(0,4,26):24,(0,4,30):24,(1,3,34):11,(2,2,18):6}
