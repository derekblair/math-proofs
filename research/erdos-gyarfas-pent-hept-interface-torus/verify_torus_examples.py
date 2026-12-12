from collections import Counter, defaultdict, deque
from itertools import combinations, product
def e(u,v):return tuple(sorted((u,v)))
def make(m,n):
 v=lambda x,y:(x%m,y%n)
 t=[]
 for x,y in product(range(m),range(n)):
  a,b,c,d=v(x,y),v(x+1,y),v(x+1,y+1),v(x,y+1)
  t.extend([(a,b,d),(b,c,d)] if (x,y)==(0,0) else [(a,b,c),(a,c,d)])
 ID={v(x,y):x*n+y for x,y in product(range(m),range(n))}
 old=[tuple(ID[x] for x in f) for f in t]
 mid={}
 def M(x,y):return mid.setdefault(e(x,y),m*n+len(mid))
 F=[]
 for x,y,z in old:
  a,b,c=M(x,y),M(y,z),M(z,x)
  F.extend(((x,a,c),(y,b,a),(z,c,b),(a,b,c)))
 return F
def check(m,n):
 F=make(m,n)
 assert len(F)==len({frozenset(f) for f in F})
 inc=defaultdict(list); N=defaultdict(set)
 for i,f in enumerate(F):
  for u,v in combinations(f,2):
   inc[e(u,v)].append(i);N[u].add(v);N[v].add(u)
 assert all(len(l)==2 for l in inc.values()) and len(N)-len(inc)+len(F)==0
 T={frozenset(f) for f in F}
 assert all(frozenset((u,v,w)) in T for (u,v) in inc for w in N[u]&N[v])
 D=[set() for _ in F]
 for (u,v),(i,j) in inc.items():
  assert len(N[u]) in (5,6,7) and len(N[v]) in (5,6,7)
  assert {len(N[u]),len(N[v])}!={5,7}
  D[i].add(j);D[j].add(i)
 assert all(len(l)==3 for l in D)
 for i in range(len(F)):
  assert all(not (D[j]&D[i]) for j in D[i])
  assert len(set.union(set(),*(D[j]-{i} for j in D[i])))==6
  assert all(len(set(F[i])&set(F[j]))==2 for j in D[i])
 # Polyhedral in the cubic dual: two primal vertices have common triangles only if joined by an edge,
 # and for an edge its two triangles are adjacent in D.
 C=Counter(map(len,N.values()))
 assert C[5]==C[7]==2 and all(k in (5,6,7) for k in C)
 return len(F),C
for m,n in ((4,4),(5,4),(11,4)):
 print(m,n,check(m,n))
