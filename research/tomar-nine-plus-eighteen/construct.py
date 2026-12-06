"""An explicit genuinely nonsplit (9+18) held auxiliary via one transversal trade."""
from itertools import combinations,product
import json
from witness import component_sizes
from slopes import add,mul
import sys
F=range(9);a,b=map(int,sys.argv[1:3])if len(sys.argv)>2 else (6,3);S={1,2,3,6}
B=[[]for _ in range(13)]
H=[[]for _ in F]
for x,r in product(F,repeat=2):
 u=next(t for t in F if add(mul(a,x),t)==r)
 v=next(t for t in F if add(mul(b,x),t)==r)
 A=9+u; C=18+v
 if x in S and u==0:A=18
 if x in S and v==0:C=9
 block=tuple(sorted((x,A,C)))
 B[r].append(block);H[add(x,r)].append(block)
edges={tuple(t[1:])for R in B[:9]for t in R}
assert len(edges)==81
for X in [B[:9],H]:
 assert all(sorted(x for t in R for x in t)==list(range(27))for R in X)
A=[set()for _ in range(27)]
for u,v in edges:A[u].add(v);A[v].add(u)
witness=next((u,v,w)for u,v,w in combinations(range(9,27),3)if v in A[u] and w in A[u]&A[v])
D= [(1,0),(0,1),(1,1),(1,2)]
def parts(d):
 rem=set(F);C=[]
 while rem:
  x=min(rem);t=tuple(sorted((x,add(x,d),add(x,add(d,d)))))
  assert set(t)<=rem
  rem-=set(t);C.append(t)
 return C
K=[parts(d[0]+3*d[1])for d in D]
for j,R in enumerate(K):B[9+j].extend(R)
P=[tuple(z for z in r if z)for R in K for r in R if 0 in r]
Traces=[]
subs=[]
for side,other,k in ((9,18,0),(18,9,0)):
 W=[p for p in range(side+1,side+9)if p not in A[side]]
 U=[p for p in range(side+1,side+9)if p not in A[other]]
 assert len(W)==len(U)==4 and len(set(W+U))==8
 vertices=[None]+[-1]*8
 for o,(r,s)in enumerate(P):
  a,c=(W if (o//2)==k else U)[o%2*2:o%2*2+2]
  vertices[r]=a;vertices[s]=c
 assert set(vertices[1:])==set(range(side+1,side+9))
 for o,R in enumerate(K):
  p=side if o//2==k else other
  Traces.append((o,side,p))
  maps=[p]+vertices[1:]
  B[9+o].extend(tuple(sorted(maps[x]for x in t))for t in R)
base={t:r for r,R in enumerate(B)for t in R}
assert len(base)==117 and len({e for R in B for t in R for e in combinations(t,2)})==351
assert all(sorted(x for t in R for x in t)==list(range(27))for R in B)
assert all(sorted(base[t]for t in R)==list(F)for R in H)
assert sorted(sum(H,[]))==sorted(sum(B[:9],[]))
assert component_sizes(B,7680)==[9,18]
print('held-components=',component_sizes(B,7680),'retained-graph triangle=',witness)
print('two K8 pair traces',Traces)
with open(sys.argv[3] if len(sys.argv)>3 else 'HELD-NONSPLIT.json','w')as f:json.dump(dict(base=B,held=H,omitted=7680,triangle=witness),f,sort_keys=True)
