from geom import *
from glue_quick import extend
from collections import Counter,defaultdict
from itertools import product,combinations
P=(5,0); Q=(5,1); L=(6,0); H=(6,4)
B0=(7,0);B3=(7,3);B4=(7,4)
O=[(8,m) for m in (1,2,3)];N=[(9,m) for m in range(4)]
BIG=[B0,B3,B4,*O,*N]
MAX=2
def pair(t,u,j):
 return max(0,2-(t[0]-t[1]),2-(u[0]-u[1]))<=j<=min(2,t[1],u[1]) and not target(t[0]+u[0]-2,t[1]+u[1]-j)
def ok(t,u):return any(pair(t,u,k) for k in range(3))
def test(n,l,a):
 R=[(0,1,2),(0,1,2)];ts=(n,a,l);ds=tuple(t[0] for t in ts)
 G,F,C=patch(R,{(1,i):d-2 for i,d in enumerate(ds)},{0},ds)
 stats=defaultdict(Counter); S=Counter()
 def walk(G,F,M,last,prev,Ftypes):
  k=len(F)-2
  p,=(F[0]&F[last])-F[prev]
  if any(p in T for j,T in F.items() if j not in (0,last)):return
  if k>=4:
   for T in (P,Q,L):
    if not ok(T,n) or not ok(T,Ftypes[last]):continue
    def hit(G,F,M,E):
     S[Ftypes+(T,)]+=1
     if S.total()<=10:print('RESIDUAL',Ftypes+(T,),flush=True)
    extend(G,F,M,*T,(0,last),tuple(i for i in F if i not in (0,last)),p,stats[k,'low'],hit)
  if k>=MAX:S[Ftypes]+=1;return
  for T in BIG:
   if not ok(T,n) or not ok(T,Ftypes[last]):continue
   def cont(G,F,M,E):walk(G,F,M,len(F)-1,last,Ftypes+(T,))
   extend(G,F,M,*T,(0,last),tuple(i for i in F if i not in (0,last)),p,stats[k,'big'],cont)
 for f in product(*[list(combinations(F[i],t[1])) for i,t in enumerate(ts)]):
  m=set.union(*[set(z) for z in f])
  if any(m&F[i]!=set(f[i]) for i in range(3)):continue
  if any(not pair(ts[i],ts[j],len(m&F[i]&F[j])) for i,j in combinations(range(3),2)):continue
  M=sum(1<<v for v in m)
  if any(target(d,(b&M).bit_count()) for b,d in cycles(G)):continue
  walk(G,F,M,1,2,ts)
 return stats,S
R=Counter()
for n,a in product(N[:2],BIG):
 l=H
 if n!=(9,0) or not ok(n,l) or not ok(n,a) or not ok(l,a):continue
 S,K=test(n,l,a)
 R.update(K)
 print(n,l,a,list(S.items()),sum(K.values()),flush=True)
 if K:print('survivor types',list(K.items()),flush=True)
assert not R
print('TOTAL',sum(R.values()),len(R),flush=True)
