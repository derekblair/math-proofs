from geom import *
from glue import extend
from collections import Counter,defaultdict
def run(P,Q,M):
 R=[(0,1,2),(0,1,2)];T=(9,8,5)
 G,F,C=patch(R,{(1,i):d-2 for i,d in enumerate(T)},{0},T)
 K=defaultdict(Counter);S=0
 seq=[(9,M),(8,2),(5,Q)]
 def walk(G,F,M,last,prev,i):
  nonlocal S
  if i==len(seq):S+=1;return
  j,=(F[0]&F[last])-F[prev]
  if any(j in A for k,A in F.items() if k not in (0,last)):return
  nxt=len(F)
  def step(G,F,M,A):walk(G,F,M,nxt,last,i+1)
  extend(G,F,M,*seq[i],(0,last),tuple(k for k in F if k not in (0,last)),j,K[i],step)
 forced= (F[1]&F[2])-F[0] if P else set()
 for A in combinations(F[1]-(F[0]|F[2]),2-P):
  marks=forced|set(A)
  M0=sum(1<<v for v in marks)
  if any(target(d,(b&M0).bit_count()) for b,d in cycles(G)):continue
  walk(G,F,M0,1,2,0)
 return K,S
for m,p,q in product((1,2,3),(0,1),(0,1)):
 if p>q:continue
 K,S=run(p,q,m)
 print(m,p,q,list(K.items()),S,flush=True)
 assert S==0 and not K[1]["extension","survive"]
