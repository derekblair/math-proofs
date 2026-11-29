"""Literal physical controls for the two disjoint-cut sizes, including CDC tours."""
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
import json
J=json.loads(Path(__file__).with_name('cut-fixtures.json').read_text())

def components(G,V):
 V=set(V);A={v:[]for v in V}
 for a,b in G:
  if a in V and b in V:A[a].append(b);A[b].append(a)
 out=[]
 while V:
  v=min(V);P=[v];V.remove(v)
  for x in P:
   for y in A[x]:
    if y in V:V.remove(y);P.append(y)
  out.append(P)
 return out

def tree_cover(V,H,S):
 A={v:[]for v in V}; C={v:[]for v in V}
 for a,b in H:A[a].append(b);A[b].append(a)
 for a,b in S:C[a].append(b);C[b].append(a)
 B={v for v in V if C[v]};g={};order=[]
 for i,K in enumerate(components(S,B)):
  r=K[0];P=[r];x=C[r][0]
  while x!=r:
   P.append(x);x=next(y for y in C[x]if y!=P[-2])
  for a in P:g[a]=i
  order.append(P)
 @cache
 def rec(v,b,p):
  if v in B:return {p<<(2*g[v])if g[v]<3 else 0:{v:p}}
  X,Y=(u for u in A[v]if u!=b)
  a,c=(z for z in (1,2,3)if z!=p)
  ans={}
  for q,r in ((a,c),(c,a)):
   for u,P in rec(X,v,q).items():
    for w,Q in rec(Y,v,r).items():ans.setdefault(u^w,{v:p,**P,**Q})
  return ans
 r=min(B);u=A[r][0];s=1<<(2*g[r])if g[r]<3 else 0
 p={r:1,**rec(u,r,1)[s]}
 R=[r];par={r:None}
 for v in R:
  for w in A[v]:
   if w not in par:par[w]=v;R.append(w)
 mask={v:0 for v in V};Cov=[[]for _ in range(4)]
 for O in order:
  y=0
  for a,b in zip(O,O[1:]+O[:1]):
   y^=p[a];mask[a]^=1<<y;mask[b]^=1<<y;Cov[y].append((a,b))
  assert y==0
 for v in R[:0:-1]:
  w=par[v]; t=mask[v];assert t.bit_count()==2
  x=0
  for i in range(4):
   if t>>i&1:Cov[i].append((v,w));x^=i
  assert x==p[v]
  mask[w]^=t
 assert mask[r]==0
 def tour(L,P):
  if not L:return
  A={v:[]for v in P}
  for a,b in L:
   if a in A and b in A:A[a].append(b);A[b].append(a)
  for R in components(L,P):
   assert all(len(A[v])==2 for v in R)
   O=[R[0]];x=A[O[0]][0]
   while x!=O[0]:
    O.append(x);x=next(y for y in A[x]if y!=O[-2])
   yield O
 return order+sum((list(tour(K,set(sum(K,()))))for K in Cov),[])

for k in (4,5):
 x=J[str(k)];n=x['n'];V=set(range(n));E=[tuple(e)for e in x['edges']];S=[tuple(e)for e in x['S']];X=set(x['shore']);Y=V-X
 H=[e for e in E if e not in S]
 assert len(V)==44 and Counter(sum(E,()))=={v:3 for v in V}
 assert len(H)==n-1 and len(components(H,V))==1
 SU=components(S,set(sum(S,())))
 assert len(SU)==4 and sorted(sum(set(Z)<=U for Z in SU)for U in (X,Y))==[2,2]
 assert len([e for e in E if (e[0]in X)^(e[1]in X)])==k
 assert all((e[0]in X)==(e[1]in X)for e in S)
 # Physical cyclic connectivity. For any deletion of up to three edges,
 # at most one surviving connected component may contain a cycle.
 for r in (1,2,3):
  for P in combinations(E,r):
   F=[e for e in E if e not in P]
   K=components(F,V)
   if r==1:assert len(K)==1
   if len(K)>1:assert sum(sum(a in U and b in U for a,b in F)>=len(U)for U in map(set,K))<=1
 C=tree_cover(V,H,S)
 assert all(3<=len(Z)==len(set(Z))for Z in C)
 assert Counter(tuple(sorted((a,b)))for Z in C for a,b in zip(Z,Z[1:]+Z[:1]))=={tuple(sorted(e)):2 for e in E}
 print('cut',k,'components',[len(components(H,U))for U in (X,Y)],'literal prescribed CDC',C)
