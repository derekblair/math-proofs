from itertools import combinations,product
from collections import Counter,defaultdict
import json
def compositions(s,n):
 if n==0:
  if s==0:yield ()
 elif n>0:
  for x in range(1,s+1):
   for t in compositions(s-x,n-1):yield (x,*t)
e=lambda a,b:tuple(sorted((a,b)))
target=lambda d,m:any(d+m<=x<=d+2*m for x in (8,16,32))
def patch(R,L,FCount):
 fill=set()
 Q=defaultdict(set);F=defaultdict(set);J=defaultdict(list);C={}
 vid=0
 def add(a,b):
  assert a!=b
  Q[a].add(b);Q[b].add(a)
 for i,r in enumerate(R):
  if i in fill:
   C[i]=vid
   for v in r:F[v].add(vid)
   for a,b in zip(r,r[1:]+r[:1]):J[e(a,b)].append(vid)
   vid+=1;continue
  P=[]
  for a,b in zip(r,r[1:]+r[:1]):
   P.append(vid);J[e(a,b)].append(vid);vid+=1
  for j,v in enumerate(r):
   d=L[i,j]
   seq=[P[j-1],*range(vid,vid+d-1),P[j]]
   vid+=d-1
   F[v].update(seq)
   for a,b in zip(seq,seq[1:]):add(a,b)
 for a,b in J.values():add(a,b)
 assert set(Q)==set(range(vid)) and all(len(row) in (2,3) for row in Q.values())
 assert [len(F[v]) for v in range(FCount)]==[8]*FCount
 return [Q[i] for i in range(vid)],F,C


rows=[(5,[(0,1,2),(0,2,3,4),(0,1,2,3,4)],1)]
for k,R,z in rows:
 R=[tuple(r) for r in R]
 seats={v:[(i,j) for i,r in enumerate(R) for j,x in enumerate(r) if x==v] for v in range(k)}
 E={e(x,y) for r in R for x,y in zip(r,r[1:]+r[:1])}
 rules=[[dict(zip(seats[v],x)) for x in compositions(8-sum(v in f for f in E),len(seats[v]))] for v in range(k)]
 for P in product(*rules):
  D={a:b for Q in P for a,b in Q.items()};G,F,C=patch(R,D,k)
  print(len(G),k,z)
  for u,adj in enumerate(G):
   print(sum(1<<i for i in range(k) if u in F[i]),len(adj),*sorted(adj))
