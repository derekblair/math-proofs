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
def patch(R,L,fill):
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
 assert [len(F[v]) for v in range(4)]==[8]*4
 return [Q[i] for i in range(vid)],F,C


for ii,(J,R) in enumerate(json.load(open('regions.json'))):
 if len(J)<2:continue
 E={(0,1),(0,2),(0,3)}|{tuple(x) for x in J}
 poss=[i for i,r in enumerate(R) if len(r)==3 and len(set(r))==3]
 for cnt in range(1,len(poss)+1):
  for A in combinations(poss,cnt):
   seats={v:[(i,j) for i,r in enumerate(R) for j,x in enumerate(r) if x==v and i not in A] for v in range(4)}
   rules=[]
   for v in range(4):
    d0=8-sum(v in e for e in E)
    rules.append([dict(zip(seats[v],z)) for z in compositions(d0,len(seats[v]))])
   for P in product(*rules):
    D={a:b for M in P for a,b in M.items()};G,F,C=patch(R,D,set(A))
    print(len(G),len(J),ii)
    for u,adj in enumerate(G):
     print(sum(1<<i for i in range(4) if u in F[i]),len(adj),*sorted(adj))
