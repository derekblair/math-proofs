from pathlib import Path
from itertools import accumulate,combinations,product
from collections import Counter
from functools import lru_cache
from pair import solve
from weld_strong import test
import sys
M={tuple('5679XY'.index(x) for x in w):int(m) for w,a,b,c,m in map(str.split,Path('MAX11.log').read_text().splitlines()) if int(m)}
TYPES=(5,6,7,9,10,11)
DOM={d:frozenset(i for i,f in enumerate(TYPES) if 2*d<=f and f-2*d!=1) for d in range(1,7)}
assert DOM[6]==frozenset()
@lru_cache(None)
def words(mode,spans):
 return tuple(w for w,b in M.items() if (b>>mode&1) and all(x in DOM[r] for x,r in zip(w,spans)))
@lru_cache(None)
def pair(r,q,d):
 return tuple((a,b) for a,b in product(DOM[r],DOM[q]) if solve(r,TYPES[a],d,q,TYPES[b]) is not None)
def setup(G,mark):
 B=tuple(accumulate((0,)+G[:-1]))
 assert len({a%15 for a in B})==15 and max(G)<=6 and all(G[i]<=5 for i in range(15) if i!=mark)
 F=tuple(next(j for j,(a,g) in enumerate(zip(B,G)) if (i-a)%30<g) for i in range(30))
 def e(i,s):return F[(i+s*15)%30]
 def side(i):return int(i%30 in B)
 C=[];skipped=0
 for i in range(15):
  s=side(i)
  assert e(i-1,s)==e(i,s) and e(i-1,1-s)!=e(i,1-s)
  J=(e(i-1,s),e(i-1,1-s),e(i,1-s),e(i-2,1-side(i-1)),e(i+1,1-side(i+1)))
  assert len(set(J))==5
  mode=(s==side(i-1))+2*(s==side(i+1))
  starts=tuple((B[j]-i+1+6)%15-6 for j in J)
  ends=tuple(a+G[j] for a,j in zip(starts,J))
  req=((0,2),(0,1),(1,2),(0,0),(2,2))
  assert all(-6<=a<=x<=y<=b<=8 for a,b,(x,y) in zip(starts,ends,req))
  assert ends[3]==0 and starts[4]==2 and mode==(starts[0]<=-1)+2*(ends[0]>=3)
  if mark in J:skipped+=1;continue
  assert min(starts)>=-5 and max(ends)<=7
  row=words(mode,tuple(G[j] for j in J))
  if not row:return (),skipped,False
  C.append((J,row))
 for i,j in combinations((k for k in range(15) if k!=mark),2):
  R=pair(G[i],G[j],(B[j]-B[i])%15)
  if not R:return (),skipped,False
  C.append(((i,j),R))
 return tuple(C),skipped,True
def run(G,mark):
 T,skipped,ok=setup(G,mark)
 S=Counter();learned={}
 print("setup",len(T),"skipped",skipped,"ok",ok,file=sys.stderr,flush=True)
 if not ok:return None,skipped,S
 @lru_cache(None)
 def closed(F):
  # F contains selected known face lengths only; the mark is zero.
  ans,n=test(G,F)
  S['quotients']+=n
  return not ans
 def learn(F):
  V=list(F)
  for i in range(15):
   f=V[i]
   if not f:continue
   V[i]=0
   if not closed(tuple(V)):V[i]=f
  X=tuple((i,TYPES.index(f)) for i,f in enumerate(V) if f)
  learned[X]=None
  S['learned']+=1
 def dfs(D,L):
  while True:
   R=list(D);J=[]
   for Q,P in L:
    A=tuple(w for w in P if all(w[k] in D[i] for k,i in enumerate(Q)))
    if not A:return None
    for k,i in enumerate(Q):R[i]=R[i]&{w[k] for w in A}
    if len(A)>1:J.append((Q,A))
   for X in learned:
    miss=-1
    for i,a in X:
     if a not in D[i]:miss=-2;break
     if len(D[i])>1:
      if miss>=0:miss=-2;break
      miss=i
    if miss==-1:return None
    if miss>=0:R[miss]=R[miss]-{a for i,a in X if i==miss}
   R=tuple(R)
   if not all(R):return None
   if R==D:break
   D,L=R,tuple(J)
  F=tuple(TYPES[next(iter(d))] if i!=mark and len(d)==1 else 0 for i,d in enumerate(D))
  k=sum(a>0 for a in F);S['nodes']+=1
  if S['nodes']%100==0:print('progress',S['nodes'],S['quotients'],S['learned'],file=sys.stderr,flush=True)
  if k>=3 and closed(F):learn(F);return None
  if k==14:return F
  _,i=min((len(d),i) for i,d in enumerate(D) if i!=mark and len(d)>1)
  for a in sorted(D[i]):
   Q=dfs(D[:i]+({a},)+D[i+1:],J)
   if Q is not None:return Q
  return None
 F=dfs(tuple(frozenset({-1}) if i==mark else DOM[r] for i,r in enumerate(G)),T)
 return F,skipped,S
if __name__=='__main__':
 k,m=map(int,sys.argv[1:3])
 G=tuple(map(int,Path('breaks.txt').read_text().splitlines()[k]))
 F,n,S=run(G,m)
 print(k,m,G[m],'closed' if F is None else 'residual',n,S['nodes'],S['quotients'],S['learned'],F)
