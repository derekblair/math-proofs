from orderkey import *
from pathlib import Path
from itertools import combinations
from collections import Counter
import ast
B=Path('breaks.txt').read_text().splitlines()
A=[ast.literal_eval(x) for x in Path('CEG.log').read_text().splitlines()]
def geo(k,m):
 G=tuple(map(int,B[k]))
 return G,ring(G),{(a,r):i for i,(a,r) in enumerate(zip(ring(G),G)) if i!=m}
def physical(Q,I):return all((a,r) in I for a,r,f in Q)
def alt(O,a,b,c,d):
 i,j=sorted((O.index(a),O.index(b)))
 return (i<O.index(c)<j)!=(i<O.index(d)<j)
source,ori,slots=geo(88,9)
hits=Counter();ex={}
for C in A:
 P=next(Q for Q,O in sorted(set(orbit(C,()))) if physical(Q,slots))
 K=key(P,ori)
 assert K==min(orbit(P,tuple(a for a in ori if a in visible(P))))
 for j in range(15):
  for flip in (False,True):
   Q,O=transform(*K,j,flip)
   assert key(Q,O)==K
 for k,m in ((88,9),(48,9),(106,9)):
  G,R,M=geo(k,m)
  counted=set()
  for Q,O in sorted(set(orbit(*K))):
   if not physical(Q,M):continue
   W=cyc(tuple(x for x in R if x in visible(Q)))
   s=(Q,O,W)
   if s in counted:continue
   counted.add(s)
   hits[k,'shape']+=1
   if O==W:hits[k,'order']+=1
   else:
    hits[k,'blocked']+=1
    if k not in ex:
     for a,b,c,d in combinations(sorted(O),4):
      choices=((a,b,c,d),(a,c,b,d),(a,d,b,c))
      for u in choices:
       x=tuple(u)
       if alt(O,*x)!=alt(W,*x):
        ex[k]=(Q,O,W,x,alt(O,*x),alt(W,*x));break
      if k in ex:break
print('canonical keys checked',len(A))
print('placements',sorted(hits.items()))
for k,x in sorted(ex.items()):print('different alternating pairs',k,x)
