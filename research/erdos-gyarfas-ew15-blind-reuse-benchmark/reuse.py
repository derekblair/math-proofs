from pathlib import Path
from itertools import accumulate
from functools import lru_cache
from collections import Counter
from blind import setup,DOM,TYPES
from weld_strong import query
import sys

def canon(F):
 assert F
 return min([tuple(sorted(((x-y)%15,r,n) for x,r,n in F)) for y,_,_ in F]
   +[tuple(sorted(((y+q-x-r)%15,r,n) for x,r,n in F)) for y,q,_ in F])
def parts(F):
 for j in range(15):
  yield tuple(((a+j)%15,r,n) for a,r,n in F)
  yield tuple(((j-a-r)%15,r,n) for a,r,n in F)
def search(G,mark,bank=()):
 T,skipped,ok=setup(G,mark);S=Counter()
 print('setup',len(T),'skipped',skipped,'ok',ok,flush=True,file=sys.stderr)
 if not ok:return None,S,set()
 B=tuple(accumulate((0,)+G[:-1]))
 pos={(B[i]%15,r):i for i,r in enumerate(G) if i!=mark}
 seen=set();clause=set();new=set()
 def add(F,seed=False):
  assert canon(F)==F and F not in seen
  seen.add(F)
  for v in parts(F):
   if all((a,r) in pos and TYPES.index(n) in DOM[r] for a,r,n in v):
    J=tuple(sorted((pos[a,r],TYPES.index(n)) for a,r,n in v))
    if J not in clause:
     clause.add(J)
     S['seed_placements' if seed else 'new_placements']+=1
 for K in sorted(bank):add(K,True)
 @lru_cache(None)
 def closed(F):
  return not outcome(F)
 def outcome(F):
  C=tuple((B[i]%15,r,f) for i,(r,f) in enumerate(zip(G,F)) if f)
  if not C:return True
  p,n=query(canon(C));S['quotients']+=n
  return p
 def learn(F):
  V=list(F)
  freq=Counter(r for i,r in enumerate(G) if i!=mark)
  for i in sorted(range(15),key=lambda i:(freq[G[i]],i)):
   a=V[i]
   if not a:continue
   V[i]=0
   if not closed(tuple(V)):V[i]=a
  K=canon(tuple((B[i]%15,r,n) for i,(r,n) in enumerate(zip(G,V)) if n))
  if K in seen:return
  add(K);new.add(K);S['learned']+=1
 def dfs(D,L):
  while True:
   R=list(D);J=[]
   for Q,P in L:
    A=tuple(w for w in P if all(w[k] in D[i] for k,i in enumerate(Q)))
    if not A:return None
    for k,i in enumerate(Q):R[i]=R[i]&{w[k] for w in A}
    if len(A)>1:J.append((Q,A))
   for X in sorted(clause):
    miss=-1
    for i,a in X:
     if a not in D[i]:miss=-2;break
     if len(D[i])>1:
      if miss>=0:miss=-2;break
      miss=i
    if miss==-1:return None
    if miss>=0:R[miss]=R[miss]-{a for i,a in X if i==miss}
   R=tuple(R)
   if not all(R):return None
   if R==D:break
   D,L=R,tuple(J)
  F=tuple(TYPES[next(iter(d))] if i!=mark and len(d)==1 else 0 for i,d in enumerate(D))
  k=sum(a>0 for a in F);S['nodes']+=1
  if S['nodes']%100==0:print('progress',dict(S),flush=True,file=sys.stderr)
  if k>=3 and closed(F):learn(F);return None
  if k==14:return F
  _,i=min((len(d),i) for i,d in enumerate(D) if i!=mark and len(d)>1)
  for a in sorted(D[i]):
   Q=dfs(D[:i]+({a},)+D[i+1:],J)
   if Q is not None:return Q
  return None
 F=dfs(tuple(frozenset({-1}) if i==mark else DOM[r] for i,r in enumerate(G)),T)
 return F,S,new
if __name__=='__main__':
 import ast
 code=sys.argv[1]
 B=Path('breaks.txt').read_text().splitlines()
 if code=='seeds':
  bank=set()
  for l in Path('CLOSED.log').read_text().splitlines():
   k,m=map(int,l.split()[:2]);G=tuple(map(int,B[k]));F,S,new=search(G,m,bank)
   assert F is None
   bank|=new
   print(k,m,dict(S),flush=True,file=sys.stderr)
  for W in sorted(bank):print(W)
 else:
  k,m=map(int,sys.argv[1:3]);G=tuple(map(int,B[k]))
  bank={ast.literal_eval(l) for l in Path(sys.argv[3]).read_text().splitlines()} if len(sys.argv)>3 else set()
  for W in bank:assert canon(W)==W and query(W)[0] is False
  F,S,new=search(G,m,bank)
  print(k,m,G[m],'closed' if F is None else 'residual',dict(S),F,flush=True)
