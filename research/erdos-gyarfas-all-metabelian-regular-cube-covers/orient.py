from itertools import combinations,product
from pathlib import Path
from collections import defaultdict,Counter
from sympy import Matrix,ZZ
from sympy.matrices.normalforms import smith_normal_form
import json
N=8
E=[(a,a^ (1<<j))for a in range(N)for j in range(3)if a<a^(1<<j)]
T=((0,1),(0,2),(0,4),(1,3),(1,5),(2,6),(3,7))
# All non-tree oriented gains are generators 1 through 5.
K={a:i+1 for i,a in enumerate(e for e in E if e not in T)}
for (a,b),i in list(K.items()):K[b,a]=-i
def reduce_word(L):
 U=[]
 for x in L:
  if x==0:continue
  if U and U[-1]==-x:U.pop()
  else:U.append(x)
 return tuple(U)
def inv(w):return tuple(-x for x in w[::-1])
def tree_frame(B):
 A=[[]for _ in range(8)]
 for a,b in B:A[a].append(b);A[b].append(a)
 W={0:()};Q=[0]
 for a in Q:
  for b in A[a]:
   if b not in W:
    W[b]=reduce_word(W[a]+(K.get((a,b),0),));Q.append(b)
 if len(W)!=8:return None
 return {e:reduce_word(W[e[0]]+(K.get(e,0),)+inv(W[e[1]]))for e in E if e not in B}
def shape(B,P):
 A={a:set()for a in range(8)}
 for a,b in B+P:A[a].add(b);A[b].add(a)
 Q=[a for a in A if len(A[a])==1]
 for a in Q:
  for b in tuple(A[a]):
   A[a].remove(b);A[b].remove(a)
   if len(A[b])==1:Q.append(b)
 roots=[v for v in A if len(A[v])==3]
 assert len(roots)==2
 u,v=roots
 paths=[]
 V=set()
 for x in sorted(A[u]):
  edge=tuple(sorted((u,x)))
  if edge in V:continue
  W=[u,x]
  while W[-1] not in roots:
   W.append(next(a for a in A[W[-1]] if a!=W[-2]))
  V.update(tuple(sorted(e))for e in zip(W,W[1:]))
  paths.append(W)
 if len(paths)==3 and all(w[-1]==v for w in paths):
  a=tuple(sorted(len(w)-1 for w in paths))
  short=[tuple(sorted(w))for w in paths if len(w)==2]
  return ('T',a),all(e in B for e in short),paths
 if len(paths)==2 and any(w[-1]==u for w in paths):
  x=next(w for w in paths if w[-1]==u);y=next(w for w in paths if w[-1]==v)
  used=y[-2];a=next(a for a in A[v]if a!=used)
  z=[v,a]
  while z[-1]!=v:z.append(next(b for b in A[z[-1]] if b!=z[-2]))
  return ('B',(len(y)-1,*sorted([len(x)-1,len(z)-1]))),True,[x,y,z]
 raise ValueError(paths)
C=set();shapes=Counter();oriented=set()
for B in combinations(E,7):
 F=tree_frame(B)
 if F is None:continue
 for P in combinations(F,2):
  s,canonical,paths=shape(B,P)
  shapes[s]+=1
  if canonical and s in [('T',(1,3,3)),('B',(1,4,4))]:
   C.add(tuple(min(w,inv(w))for w in [F[k] for k in P]))
   directions=[]
   for path in paths:
      for a,b in zip(path,path[1:]):
          e=tuple(sorted((a,b)))
          if e in P:directions.append(F[e] if a<b else inv(F[e]))
   assert len(directions)==2
   if s[0]=='T':
      V=[tuple(directions),tuple(reversed(directions)),tuple(inv(w)for w in directions),tuple(inv(w)for w in reversed(directions))]
   else:
      V=[(a,b) for a in (directions[0],inv(directions[0])) for b in (directions[1],inv(directions[1]))]
      V += [(b,a)for a,b in V]
   oriented.add(('theta' if s[0]=='T' else 'b1',*min(V)))
