from verify6 import G,norm,rank_mask,solve,placements,setup,native,canon,key
from pathlib import Path
from itertools import combinations
from score import TYPES
from orderkey import ring,lift_order
from weld_crossing import query
M=frozenset((0,1,2,9,12,13,14))
F0=tuple(G);R=rank_mask(G,M)[2]
S=T=V0=K0=None
for label,V,fn in [
 ('original',G,lambda i:i),
 ('rotation',G[1:]+G[:1],lambda i:(i-1)%15),
 ('reflection',G[::-1],lambda i:14-i),
 ('reflected mate',G,lambda i:(18-i)%15)]:
 X=frozenset(map(fn,M));m=V.index(6)
 K=set(range(15))-X
 A,B=placements(V,X);F=placements(V,m)
 assert (A,B)==tuple({W for W in H if all(i in K for i,v in W)} for H in F)
 U,n,ok=setup(V,X);base,_,ok0=setup(V,m)
 assert ok and ok0 and U==tuple((I,W) for I,W in base if set(I)<=K)
 pairs=[I for I,W in U if len(I)==2];q=[I for I,W in U if len(I)==5]
 assert len(pairs)==len(set(pairs))==28 and set(pairs)==set(combinations(sorted(K),2))
 assert len(q)==15-n and all(len(set(I))==5 and set(I)<=K for I in q)
 rank=[-1]*15
 for i in range(15):rank[fn(i)]=R[i]
 assert tuple(rank)==rank_mask(V,X)[2]
 leaves=[]
 assert solve(V,X,A|B,rank=rank,on_leaf=leaves.append)==(5,122,True)
 assert len(leaves)==len(set(leaves))==5
 if S is None:S=(A,B);T=U;V0=leaves
 move=lambda C:{tuple(sorted((fn(i),v) for i,v in W)) for W in C}
 assert (A,B)==tuple(map(move,S)) and norm(U)==norm(T,fn)
 assert {tuple(L[fn(i)] for i in range(15)) for L in leaves}==set(V0)
 F=[]
 for L in leaves:
  root=tuple((a,r,TYPES[f]) for a,r,f in zip(ring(V),V,L) if f>=0)
  assert len(root)==8
  O=key(root,ring(V))
  # Recompute both proof routes, independently of whether any
  # crossing optimization was selected.
  A0=canon(root);N=native(A0);Y=query(O[0],lift_order(O[1]))
  assert N[0] is False and Y[0] is False
  F.append((A0,O))
  if label=='original':print('seven residual',L,'native',N,'ordered',Y,flush=True)
 if K0 is None:K0=F
 assert set(F)==set(K0) and len(set(F))==5
 print('seven',label,''.join(map(str,V)),sorted(X),'pair/quintet',28,len(q),'clauses',len(A),len(B-A),'static',len(leaves),122,'geometric residual zero',flush=True)
