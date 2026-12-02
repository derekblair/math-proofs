from geom import *
from glue import extend
from collections import Counter,defaultdict
def run(N,L,B,C):
 R=[(0,1,2),(0,1,2)];T=(9,B[0],L[0]);Q=(N,B,L)
 G,F,c=patch(R,{(1,i):d-2 for i,d in enumerate(T)},{0},T)
 K=Counter();K2=Counter();K3=Counter();K4=Counter();S=0;p,=(F[0]&F[1])-F[2]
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
    y,=(F[0]&F[2])-F[1]
    if any(y in F[v] for v in (3,4)):return
    for E in ((5,1),(8,1),(8,2),(9,0),(9,1)):
     def again(G,F,M,sel):
      nonlocal S
      if E==(5,1):
       S+=1;return
      z,=(F[0]&F[5])-F[2]
      if any(z in F[v] for v in (1,3,4)):return
      def done(G,F,M,chosen):
       nonlocal S
       S+=1
      extend(G,F,M,6,4,(0,5),(1,2,3,4),z,K4,done)
     extend(G,F,M,*E,(0,2),(1,3,4),y,K3,again)

   extend(G,F,M,6,4,(0,3),(1,2),x,K2,hit)
  extend(G,F,M,*C,(0,1),(2,),p,K,step)
 return K,K2,K3,K4,S
for L,C,n in [((5,0),(9,1),2352),((5,0),(9,2),12432),((6,0),(9,1),106)]:
 R=run((9,1),L,(9,0),C)
 print(L,C,R,flush=True)
 assert R[-1]==0 and R[2]["extension","tested"]==n
