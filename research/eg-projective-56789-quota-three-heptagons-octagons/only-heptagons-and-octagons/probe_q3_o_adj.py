from geom import *
from glue import extend
from collections import Counter,defaultdict
def run(N,L,B,C):
 R=[(0,1,2),(0,1,2)];T=(9,8,L[0]);Q=(N,B,L)
 G,F,c=patch(R,{(1,i):d-2 for i,d in enumerate(T)},{0},T)
 K=Counter();K2=Counter();S=0;p,=(F[0]&F[1])-F[2]
 V=set(range(len(G)))
 for masks in product(*[list(combinations(F[i],q[1])) for i,q in enumerate(Q)]):
  mset=set().union(*map(set,masks))
  if any(mset&F[i]!=set(masks[i]) for i in range(3)):continue
  M=sum(1<<v for v in mset)
  if any(target(d,(b&M).bit_count()) for b,d in cycles(G)):continue
  def step(G,F,M,E):
   x,=(F[0]&F[3])-F[1]
   if x in F[2]:return
   def hit(G,F,M,E):
    nonlocal S
    S+=1
   extend(G,F,M,6,4,(0,3),(1,2),x,K2,hit)
  extend(G,F,M,*C,(0,1),(2,),p,K,step)
 return K,K2,S
found={}; totals=Counter()
for n,l,b,c in product([(9,0),(9,1)],[(5,0),(5,1),(6,0)],[(8,1),(8,2)],[(8,1),(8,2),(8,3)]):
 K,K2,S=run(n,l,b,c)
 totals['first tested']+=K['extension','tested']
 totals['first survive']+=K['extension','survive']
 totals['second tested']+=K2['extension','tested']
 if S:found[n,l,b,c]=S;print(n,l,b,c,K,K2,S,flush=True)
assert found=={((9,1),(5,0),(8,1),(8,3)):3}
print(totals,found)

