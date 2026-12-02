from geom import *
from glue import extend
from collections import Counter,defaultdict
P=(5,0); Q=(5,1); L=(6,0); H=(6,4)
B0=(7,0);B3=(7,3);B4=(7,4)
O=[(8,m) for m in (1,2,3)];N=[(9,m) for m in range(4)]
BIG=[B0,B3,B4,*O,*N]
def pair(t,u,j):
 return max(0,2-(t[0]-t[1]),2-(u[0]-u[1]))<=j<=min(2,t[1],u[1]) and not target(t[0]+u[0]-2,t[1]+u[1]-j)
def ok(t,u):return any(pair(t,u,k) for k in range(3))
def test(n,l,a):
 R=[(0,1,2),(0,1,2)];ts=(n,a,l);ds=tuple(t[0] for t in ts)
 G,F,C=patch(R,{(1,i):d-2 for i,d in enumerate(ds)},{0},ds)
 stats=defaultdict(Counter); S=Counter()
 def walk(G,F,M,last,prev,Ftypes):
  if len(F)==5:
   S[Ftypes]+=1;return
  p,=(F[0]&F[last])-F[prev]
  if any(p in T for j,T in F.items() if j not in (0,last)):return
  choices=[B0]
  for T in choices:

   if not ok(T,n) or not ok(T,Ftypes[last]):continue
   def cont(G,F,M,E):walk(G,F,M,len(F)-1,last,Ftypes+(T,))
   extend(G,F,M,*T,(0,last),tuple(i for i in F if i not in (0,last)),p,stats[len(F)],cont)
 for f in product(*[list(combinations(F[i],t[1])) for i,t in enumerate(ts)]):
  m=set.union(*[set(z) for z in f])
  if any(m&F[i]!=set(f[i]) for i in range(3)):continue
  if any(not pair(ts[i],ts[j],len(m&F[i]&F[j])) for i,j in combinations(range(3),2)):continue
  M=sum(1<<v for v in m)
  if any(target(d,(b&M).bit_count()) for b,d in cycles(G)):continue
  walk(G,F,M,1,2,ts)
 return stats,S
R=Counter()
for a in [(8,1),(9,0),(9,3)]:
 n=(9,3);l=H
 if not ok(n,a) or not ok(l,a):continue
 S,K=test(n,l,a)
 R.update(K)
 print(n,l,a,list(S.items()),sum(K.values()),flush=True)
 assert not K
 assert S[3]["extension","tested"]=={(8,1):40,(9,0):10,(9,3):375}[a]
 assert S[4]["extension","tested"]==(924 if a==(9,3) else 0)
 assert not S[4]["extension","survive"]
 if K:print('survivor types',list(K.items()),flush=True)
print('TOTAL',sum(R.values()),len(R),flush=True)
