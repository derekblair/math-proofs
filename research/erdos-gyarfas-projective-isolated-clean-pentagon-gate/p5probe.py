from local import *
from collections import Counter
from dense4 import candidates,cert
def maxflows(F,G,k=None):
 best=(0,())
 def f(i,L,cur):
  nonlocal best
  if cur>best[0]:best=cur,tuple(L)
  if len(L)==len(F)//2 or (k is not None and len(L)==k):return
  for j in range(i,len(G)):
   T=L+[G[j]]
   if cert(F,T):f(j,T,cur+G[j][0])
 f(0,[],0)
 return best
def p5(F):
 v=diff(F,(1,1))
 return [(10,(1,1),(0,1,1,1,1))] if v is not None and ok(v+(0,1,1,1,1)) else []
# denominator 30 rather than 10; 10/30 per P5 attachment.
if __name__=="__main__":
 for d in range(8,12):
  C={};S=[]
  for F in H.get(d,tuple(t for t in combinations_with_replacement(range(6),d) if ok(t))):
   q=p5(F)
   if not q:continue
   a,t=maxflows(F,candidates(F))
   b,u=maxflows(F,q)
   v=3*a+b
   C[v]=C.get(v,0)+1
   if v>30*(d-6):S.append((v,F,t,u))
  assert max(C,default=0)=={8:0,9:25,10:100,11:130}[d] and not S
  print(d,'max overapprox',max(C,default=0),len(S),'examples',S[:6],flush=True)
