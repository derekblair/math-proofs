# Exact ideal-DAG replay for the ladder rank-CDF guard.
from functools import lru_cache
from fractions import Fraction as Q

def ideals(P):
 n=len(P);full=(1<<n)-1
 @lru_cache(None)
 def f(s):
  if s==full:return 1
  return sum(f(s|1<<i) for i in range(n) if not(s>>i&1) and not(P[i]&~s))
 f(0);return f

def ladder(n,broken):
 p=[0]*n
 for i in range(n):
  for d in (2,3):
   if i>=d and (d==2 or i-d not in broken):p[i]|=1<<(i-d)|p[i-d]
 return p

def exact(P):
 n=len(P); N=(1<<n)-1; f=ideals(P); E=f(0); F={0:1}; H=[[0]*n for _ in P]; C=[[0]*n for _ in P]
 for r in range(n):
  G={}
  for s,x in F.items():
   for i in range(n):
    if s>>i&1 or P[i]&~s:continue
    t=s|1<<i;G[t]=G.get(t,0)+x;w=x*f(t);H[i][r]+=w;v=N^t
    while v:
     b=v&-v;C[i][b.bit_length()-1]+=w;v^=b
  F=G
 o=sorted(range(n),key=lambda i:-sum(2*x>E for x in C[i]))
 assert all(2*C[i][j]>E for x,i in enumerate(o) for j in o[x+1:])
 pairs=[]
 for i,j in zip(o,o[1:]):
  if 3*C[j][i]<E:continue
  x=0;mx=0
  for u,v in zip(H[i],H[j]):x+=u-v;mx=max(x,mx)
  if 3*mx<=E:pairs.append((i,j,Q(C[j][i],E),Q(mx,E)))
 return o,pairs
for n in range(10,41):
 o,pairs=exact(ladder(n,{1,n-5}))
 assert [(i,j) for i,j,_,_ in pairs if (i,j)==(0,1)]==[(0,1)]
 _,_,balance,gap=next(p for p in pairs if p[:2]==(0,1))
 assert o[:2]==[0,1] and 2*balance+gap==1 and balance>Q(1,3)
 if n==14: assert (balance,gap)==(Q(254,725),Q(217,725))
 print(n,balance,gap)
