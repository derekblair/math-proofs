from geom import *
from glue import extend
from collections import Counter,defaultdict
def run(N,L,B,C):
 R=[(0,1,2),(0,1,2)];T=(9,B[0],L[0]);Q=(N,B,L)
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
from collections import Counter
F=Counter();tot=Counter()
for w in ('NO','ON'):
 for n,l,b,c in product([(9,0),(9,1)],[(5,0),(5,1),(6,0)], ([(9,0),(9,1)] if w[0]=='N' else [(8,1),(8,2)]), ([(9,i) for i in range(4)] if w[1]=='N' else [(8,i) for i in (1,2,3)])):
  K,K2,S=run(n,l,b,c)
  tot[w,'first']+=K['extension','tested'];tot[w,'second']+=K2['extension','tested']
  if S:print(w,n,l,b,c,K,K2,S,flush=True);F[w]+=S
print(F,tot,flush=True)
assert not F
assert tot=={('ON','first'):9530,('NO','first'):5101,('ON','second'):3103,('NO','second'):2004}
