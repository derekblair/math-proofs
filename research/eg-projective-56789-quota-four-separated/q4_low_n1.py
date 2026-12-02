from geom import *
from glue import extend
from collections import Counter
T=(9,5,5);R=[(0,1,2),(0,1,2)]
G,F,C=patch(R,{(1,i):d-2 for i,d in enumerate(T)},{0},T)
j,=(F[0]&F[1])-F[2]
for both in (0,1):
 W=Counter();Z=Counter();S=Counter()
 M=1<<(C[0] if both else j)
 if any(target(d,(b&M).bit_count()) for b,d in cycles(G)):
  print("init hit",both);continue
 for E in (((9,1),) if not both else ((8,1),(9,0),(9,1))):
  def step(G,F,M,E):
   k,=(F[0]&F[3])-F[1]
   if k in F[2]:return
   def done(G,F,M,E):S['survive']+=1
   extend(G,F,M,6,0,(0,3),(1,2),k,Z,done)
  extend(G,F,M,*E,(0,1),(2,),j,W,step)
 print(both,W,Z,S)
 assert not S and not W['extension','survive']
 assert W['extension','tested']==(40 if both else 11)
