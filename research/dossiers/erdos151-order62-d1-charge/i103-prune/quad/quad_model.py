from collections import Counter
from itertools import combinations,permutations,product
from functools import lru_cache
from cert_model import Model

def opts(links,d):
 BASE={(0,4),(1,4),(3,3),(4,2)}
 choices=set()
 for k,E in enumerate(links):
  if (k,d) in BASE:continue
  N=[{y if x==u else x for x,y in E if u in (x,y)} for u in range(8)]
  for root,H in enumerate(N):
   if len(H)!=d:continue
   far=set(range(8))-H-{root}
   mask={v:N[v]&H for v in far}
   for Q4 in [None]+sorted(far):
    if any(len(t)>2+int(v==Q4) for v,t in mask.items()):continue
    w={v:2+int(v==Q4)-len(t) for v,t in mask.items()}
    eligible=[(i,j) for i,j in E if i in far and j in far and w[i] and w[j]]
    best=0
    for a in product(*[range(1+min(w[i],w[j])) for i,j in eligible]):
     c=Counter()
     for (i,j),q in zip(eligible,a):c[i]+=q;c[j]+=q
     if all(c[x]<=w[x] for x in far):best=max(best,sum(a))
    for Q in permutations(H):
     code={v:sum(1<<Q.index(h) for h in t) for v,t in mask.items()}
     m=tuple(sorted(code.values()))
     choices.add((m,best,-1 if Q4 is None else code[Q4]))
 return sorted(choices)

@lru_cache(maxsize=None)
def cached(links,d):return opts(links,d)

def fixed104(O,D,links):
 links=tuple(tuple(tuple(e) for e in l) for l in links)
 N=[{v for v in range(12) if b>>v&1} for b in O]+[set() for _ in range(3)]
 D=[{j for j in range(12) if a>>j&1} for a in D]
 S={u for u in range(9) if len(D[u])==3}
 P={u:{v for v in range(12) if v!=u and v not in N[u]|D[u] and not N[u]&N[v]} for u in S}
 hi={u for u in S if len(N[u])==3 and len(P[u])>=2 or len(N[u])==4 and len(P[u])>=1}
 if any(u not in N[v] for u,v in combinations(sorted(hi),2)):return None
 M=Model();AL={}
 mask=lambda u,T:sum(1<<j for j,v in enumerate(sorted(N[u])) if v in T)
 for u in sorted(S):
  d=len(N[u])
  pool=[a for a in cached(links,d) if a[1]>=len(P[u])]
  if not pool:return None
  AL[u]=[(M.var(),Counter(m),q) for m,b,q in pool]
 def bad(T):
  return set(T)<=S and all(v not in N[u] for u,v in combinations(T,2))
 X={};Y={}
 for T in combinations(range(12),3):
  if bad(T):continue
  ub=min([3]+[max(C[mask(u,T)]-int(q==mask(u,T)) for j,C,q in AL[u]) for u in T if u in S])
  if ub>0:X[T]=M.var(ub)
 for T in combinations(range(12),4):
  if not hi.issubset(T) or bad(T):continue
  if any(not any(q==(mask(u,T) if u in T else -1) for j,C,q in rows) for u,rows in AL.items()):continue
  if any(not (len(N[u]&set(T))==2 and len(P[u]&set(T))==1 or len(N[u])==3 and len(N[u]&set(T))==1 and len(P[u]&set(T))==2) for u in hi):continue
  Y[T]=M.var(1)
 if not Y:return None
 M.eq([(y,1) for y in Y.values()],1)
 Z={**X,**Y}
 owner=[[(z,1) for T,z in Z.items() if v in T] for v in range(12)]
 for v,l in enumerate(owner):M.eq(l,11-len(N[v])-int(v!=11)-len(D[v]))
 for u,rows in AL.items():
  M.eq([(a,1) for a,_,_ in rows],1)
  for m in range(1<<len(N[u])):
   M.eq([(x,1) for T,x in X.items() if u in T and mask(u,T)==m]+[(a,-(C[m]-int(q==m))) for a,C,q in rows if C[m]-int(q==m)],0)
   M.eq([(x,1) for T,x in Y.items() if u in T and mask(u,T)==m]+[(a,-1) for a,C,q in rows if q==m],0)
  for v in P[u]:
   M.row([(x,1) for T,x in Z.items() if u in T and v in T],lo=2)
 for Q in combinations(range(12),4):
  M.row([(X[T],1) for T in combinations(Q,3) if T in X]+([(Y[Q],1)] if Q in Y else []),hi=4-max(len(D[u]&set(Q)) for u in Q))
 for v in range(12):
  U=[u for u in range(9) if N[u] and u!=v and u not in N[v]]
  for b in range(1,len(U)+1):
   for W in combinations(U,b):
    if any(u in N[w] for u,w in combinations(W,2)):continue
    common=len(set().union(*(N[u] for u in W))&N[v])
    low=b-common-len(D[v]&set(W))
    if low>0:M.row([(x,1) for T,x in Z.items() if v in T and set(W)&set(T)],lo=low)
 return M

