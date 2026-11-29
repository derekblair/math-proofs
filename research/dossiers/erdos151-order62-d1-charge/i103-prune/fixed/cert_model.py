from itertools import combinations,product,permutations
from collections import Counter
from math import inf
from fractions import Fraction as F
from functools import lru_cache

class Model:
 def __init__(self):
  self.up=[]; self.I=[]; self.J=[]; self.V=[]; self.lo=[]; self.hi=[]
 def var(self,ub=1):
  x=len(self.up);self.up.append(ub);return x
 def row(self,a,lo=-inf,hi=inf):
  r=len(self.lo);self.lo.append(lo);self.hi.append(hi)
  for j,v in a:self.I.append(r);self.J.append(j);self.V.append(v)
 def eq(self,a,v):self.row(a,v,v)

@lru_cache(maxsize=None)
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
   if any(len(t)>2 for t in mask.values()):continue
   w={v:2-len(t) for v,t in mask.items()}
   eligible=[(i,j) for i,j in E if i in far and j in far and w[i] and w[j]]
   best=0
   for a in product(*[range(1+min(w[i],w[j])) for i,j in eligible]):
    c=Counter()
    for (i,j),q in zip(eligible,a):c[i]+=q;c[j]+=q
    if all(c[x]<=w[x] for x in far):best=max(best,sum(a))
   for Q in permutations(H):
    m=tuple(sorted(sum(1<<Q.index(h) for h in t) for t in mask.values()))
    choices.add((m,best))
 return sorted(choices)

def fixed(O,D,debt,links):
 links=tuple(tuple(map(tuple,E)) for E in links)
 N=[{v for v in range(12) if b>>v&1} for b in O]+[set() for _ in range(3)]
 D=[{j for j in range(12) if a>>j&1} for a in D]
 S={u for u in range(9) if len(D[u])==3}
 P={u:{v for v in range(12) if v!=u and v not in N[u]|D[u] and not N[u]&N[v] and v!=debt} for u in S}
 M=Model();AL={}
 mask=lambda u,T:sum(1<<j for j,v in enumerate(sorted(N[u])) if v in T)
 for u in sorted(S):
  pool=[a for a in opts(links,len(N[u])) if a[1]>=len(P[u])]
  if not pool:return None
  AL[u]=[(M.var(),Counter(m)) for m,b in pool]
 X={}
 for T in combinations(range(12),3):
  if set(T)<=S and all(v not in N[u] for u,v in combinations(T,2)):continue
  ub=min([3]+[max(C[mask(u,T)] for j,C in AL[u]) for u in T if u in S])
  if ub>0:X[T]=M.var(ub)
 owner=[[ (x,1) for T,x in X.items() if v in T] for v in range(12)]
 for v,l in enumerate(owner):M.eq(l,11-len(N[v])-int(v!=11)-len(D[v])-int(v==debt))
 for u,rows in AL.items():
  M.eq([(a,1) for a,_ in rows],1)
  for m in range(1<<len(N[u])):
   M.eq([(x,1) for T,x in X.items() if u in T and mask(u,T)==m]+[(a,-C[m]) for a,C in rows if C[m]],0)
  for v in P[u]:
   M.row([(x,1) for T,x in X.items() if u in T and v in T],lo=2)
 for Q in combinations(range(12),4):
  M.row([(X[T],1) for T in combinations(Q,3) if T in X],hi=4-max(len(D[u]&set(Q)) for u in Q))
 for v in range(12):
  U=[u for u in range(9) if N[u] and u!=v and u not in N[v]]
  for b in range(1,len(U)+1):
   for W in combinations(U,b):
    if any(u in N[w] for u,w in combinations(W,2)):continue
    common=len(set().union(*(N[u] for u in W))&N[v])
    low=b-common-int(v==debt)-len(D[v]&set(W))
    if low>0:M.row([(x,1) for T,x in X.items() if v in T and set(W)&set(T)],lo=low)
 return M

def ineq(M):
 if M is None:return None
 rows=[{} for _ in M.lo]
 for i,j,v in zip(M.I,M.J,M.V):rows[i][j]=rows[i].get(j,0)+v
 a=[];b=[]
 for r,lo,hi in zip(rows,M.lo,M.hi):
  r={j:v for j,v in r.items() if v}
  if hi<=1e20:a.append(r);b.append(int(hi))
  if lo>=-1e20:a.append({j:-v for j,v in r.items()});b.append(int(-lo))
 for j,u in enumerate(M.up):a.append({j:1});b.append(u)
 return a,b,len(M.up)
def check(A,p):
 if A is None:return p==[]
 a,b,n=A
 s=Counter();w=0
 for i,x in p:
  x=x if isinstance(x,int) else F(x)
  if not x>0 or not 0<=i<len(a):return False
  w+=x*b[i]
  for j,y in a[i].items():s[j]+=x*y
 return w<0 and min(s.values(),default=0)>=0
