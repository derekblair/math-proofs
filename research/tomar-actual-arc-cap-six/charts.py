"""Enumerate all depth-four membership charts of seven selected planes."""
from itertools import combinations,permutations
from collections import Counter
from functools import cache
import json
R=range(7)
P=list(combinations(R,2))
T=list(combinations(R,3))
Q=list(combinations(R,4))
def mask(a):return sum(1<<p for p in a)
Qp=[tuple(P.index(p)for p in combinations(t,2))for t in Q]
Qt=[mask(T.index(p)for p in combinations(t,3))for t in Q]
PS=[[i for i,t in enumerate(Qp)if p in t]for p in range(21)]
def charts(E):
 E={tuple(sorted(e))for e in E}
 req=tuple(1+(p in E)for p in P)
 nodes=0
 def rec(req,U,Y):
  nonlocal nodes
  nodes+=1
  todo=[i for i,n in enumerate(req)if n]
  if not todo:yield tuple(sorted(Y));return
  D=[i for i in range(35)if not (U&Qt[i]) and all(req[p] for p in Qp[i])]
  options=[]
  for e in todo:
   C=[i for i in D if e in Qp[i]]
   Z=[]
   for v in combinations(C,req[e]):
    if len(v)==2 and (Qt[v[0]]&Qt[v[1]]):continue
    r=list(req);q=U
    for i in v:
     for p in Qp[i]:r[p]-=1
     q|=Qt[i]
    if min(r)<0:continue
    Z.append((tuple(r),q,v))
   if not Z:return
   if not options or len(Z)<len(options):options=Z
  for r,q,v in options:yield from rec(r,q,Y+v)
 allq=list(rec(req,0,()))
 assert len(allq)==len(set(allq))
 op=[]
 for S in permutations(R):
  if {tuple(sorted(S[i]for i in a))for a in E}==E:
   op.append([Q.index(tuple(sorted(S[i]for i in a)))for a in Q])
 buckets={min(tuple(sorted(p[i]for i in q))for p in op)for q in allq}
 print('raw charts, auto, orbits, search nodes',len(allq),len(op),len(buckets),nodes,flush=True)
 return E,[tuple(Q[i]for i in q)for q in sorted(buckets)]
kind={
 'XY':[(i,j)for i,j in P if i<3],
 'Y-K33':[(i,j)for i,j in P if i<3 and 3<=j<6],
 'Y-prism':list(combinations(range(3),2))+list(combinations(range(3,6),2))+[(i,i+3)for i in range(3)],
}
C={}
for k,e in kind.items():
 print(k,flush=True)
 E,O=charts(e)
 A=[0]*(4 if k=='XY' else 3)
 for i in R:
  if k=='XY':A += [1<<i]*int(i>=3)
  else:A += [1<<i]*(1+(i==6))
 A.extend(mask(e)for e in sorted(E))
 X=[]
 for q in O:
  V=tuple(T0 for T0 in T if not any(set(T0)<=set(m)for m in q))
  a=A+[mask(t)for t in V]+[mask(t)for t in q]
  assert len(a)==40 and all(sum(v>>i&1 for v in a)==13 for i in R)
  X.append(a)
 C[k]=X
with open('CHARTS.json','w')as f:json.dump(C,f,sort_keys=True)
