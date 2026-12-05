"""Prototype fixed-embedding exact P21 linear relaxation, with Cp-aware stocks."""
from itertools import combinations
from collections import Counter
from functools import lru_cache
from cert_model import Model,opts
A12=set(range(12))

@lru_cache(maxsize=None)
def candidate_options(links,d,n,cp):
 result=set()
 for masks,b in opts(links,d):
  if cp and (0 not in masks or n>2):continue
  if n>b:continue
  C=Counter(masks)
  if cp:C[0]-=1
  result.add(tuple(sorted((m,q) for m,q in C.items() if q)))
 return tuple(sorted(result))

def fixed21(O,B,h,t,links):
 links=tuple(tuple(tuple(e) for e in q) for q in links)
 N=[{v for v in range(12) if b>>v&1} for b in O]+[set() for _ in range(3)]
 D=[{v for v in range(12) if b>>v&1} for b in B]
 S={u for u in range(9) if u!=h and len(D[u])==3+int(u==t)}
 P={u:A12-(N[u]|D[u]|{u}) for u in S}
 for u in S:P[u]={v for v in P[u] if not N[u]&N[v]}
 # The physical Cp could be ghost-targeted when t<0. For D-star
 # inequalities drop all potentially pseudo pairs, not merely one.
 def truepair(u,v):
  if h not in (u,v):return True
  w=v if u==h else u
  return w!=t if t>=0 else w<9
 M=Model();AL={}
 mask=lambda u,T:sum(1<<j for j,v in enumerate(sorted(N[u])) if v in T)
 for u in sorted(S):
  pool=candidate_options(links,len(N[u]),len(P[u]),u==t)
  if not pool:return None
  AL[u]=[(M.var(),dict(q)) for q in pool]
 X={}
 for T in combinations(range(12),3):
  if set(T)<=S and all(v not in N[u] for u,v in combinations(T,2)):continue
  ub=min([3]+[max(C.get(mask(u,T),0) for _,C in AL[u]) for u in T if u in S])
  if ub:X[T]=M.var(ub)
 for v in range(12):
  M.eq([(x,1) for T,x in X.items() if v in T],11-len(N[v])-int(v!=h)-len(D[v]))
 for u,rows in AL.items():
  M.eq([(a,1) for a,C in rows],1)
  for m in range(1<<len(N[u])):
   M.eq([(x,1) for T,x in X.items() if u in T and mask(u,T)==m]+
        [(a,-C[m]) for a,C in rows if C.get(m)],0)
  for v in sorted(P[u]):
   M.row([(x,1) for T,x in X.items() if u in T and v in T],lo=2)
 for Q in combinations(range(12),4):
  M.row([(X[T],1) for T in combinations(Q,3) if T in X],
        hi=4-max(sum(truepair(u,v) for v in D[u]&set(Q)) for u in Q))
 for v in range(12):
  U=[u for u in range(9) if N[u] and u!=v and u not in N[v]]
  for b in range(1,len(U)+1):
   for W in combinations(U,b):
    if any(u in N[w] for u,w in combinations(W,2)):continue
    common=len(set().union(*(N[u] for u in W))&N[v])
    low=b-common-len(D[v]&set(W))
    if low>0:M.row([(x,1) for T,x in X.items() if v in T and set(W)&set(T)],lo=low)
 return M
