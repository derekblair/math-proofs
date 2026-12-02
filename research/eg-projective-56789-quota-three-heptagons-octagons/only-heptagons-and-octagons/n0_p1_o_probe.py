from geom import *
from glue import extend
from collections import Counter, defaultdict
R=[(0,1,2),(0,1,2)];T=(9,8,5)
G,F,C=patch(R,{(1,i):d-2 for i,d in enumerate(T)},{0},T)
def test(seq):
 K=defaultdict(Counter);S=0
 def walk(G,F,M,last,prev,i):
  nonlocal S
  if i==len(seq):S+=1;return
  j,=(F[0]&F[last])-F[prev]
  if any(j in U for a,U in F.items() if a not in (0,last)):return
  nxt=len(F)
  def step(G,F,M,E):walk(G,F,M,nxt,last,i+1)
  extend(G,F,M,*seq[i],(0,last),tuple(a for a in F if a not in (0,last)),j,K[i],step)
 p,=(F[1]&F[2])-F[0]
 for A in combinations(F[1]-(F[0]|F[2]),1):
  M=(1<<p)|sum(1<<v for v in A)
  if any(target(d,(b&M).bit_count()) for b,d in cycles(G)):continue
  walk(G,F,M,1,2,0)
 return K,S
B=(7,0); P=(5,0); O=(8,2); Q=(8,3)
for seq,want in zip(product((O,Q),repeat=2),(3563,2922,3732,3428)):
 K,S=test(seq)
 print(seq,list(K.items()),S,flush=True)
 assert S==0 and K[max(K)]['extension','tested']==want
