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
 for A in combinations(F[1]-(F[0]|F[2]),2):
  M=sum(1<<v for v in A)
  if any(target(d,(b&M).bit_count()) for b,d in cycles(G)):continue
  walk(G,F,M,1,2,0)
 return K,S
B=(7,0); P=(5,0); O=(8,2); Q=(8,3)
for n in (2,3,4):
 for mid in product((O,Q),repeat=n-2):
  seq=(*mid,O,P,B,B)
  K,S=test(seq)
  print(n,mid,list(K.items()),S,flush=True)
  assert not S
