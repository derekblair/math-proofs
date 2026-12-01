from itertools import combinations,product
from collections import Counter,defaultdict
import json,os
CENTER=int(os.environ.get("CENTER","4"))
def compositions(s,n):
 if n==0:
  if s==0:yield ()
 elif n>0:
  for x in range(1,s+1):
   for t in compositions(s-x,n-1):yield (x,*t)
def cycles(G):
 n=len(G);F=set()
 for first in range(n):
  def dfs(last,m,d,sec):
   if d>=3 and first in G[last] and last>sec:F.add((m,d))
   for x in G[last]:
    if x>first and not (m>>x)&1:
     dfs(x,m|(1<<x),d+1,sec if d>1 else x)
  dfs(first,1<<first,1,-1)
 return list(F)
e=lambda a,b:tuple(sorted((a,b)))
target=lambda d,m:any(d+m<=x<=d+2*m for x in (8,16,32))
def patch(R,L,fill,degrees):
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
 assert [len(F[v]) for v in range(6)]==[5,*degrees]
 assert F[0]=={C[i] for i in range(5)}
 return [Q[i] for i in range(vid)],F,C
stats=Counter();bad=[]
def norm(r):
 return min(x[i:]+x[:i] for i in range(len(r)) for x in (r,r[::-1]))
group=[{i:((off+s*(i-1))%5)+1 for i in range(1,6)} for off in range(5) for s in (1,-1)]
def shape(J,R,h):
 return tuple(sorted(e(h[a],h[b]) for a,b in J)),tuple(sorted(norm(tuple(h[x] for x in r)) for r in R))
for J,R in json.load(open('regions.json')):
 if len(J)>int(os.environ.get("MAX_CHORDS","5")):continue
 assert CENTER==5
 family=[shape(J,R,h) for h in group]
 old=shape(J,R,group[0])
 if old!=min(family):continue
 stabilize=[h for h,new in zip(group,family) if new==old]
 k=len(J)
 R=[(0,i,i%5+1) for i in range(1,6)]+R
 forced=set(range(5))
 more=[i for i,r in enumerate(R) if i not in forced and len(r)==3]
 for t in range(len(more)+1):
  for choice in combinations(more,t):
   fill=forced|set(choice)
   seats={v:[(i,j) for i,r in enumerate(R) if i not in fill for j,x in enumerate(r) if x==v] for v in range(1,6)}
   for types in product(((7,4),(8,3),(9,2),(9,3)),repeat=5):
    tw={tuple(types[h[i]-1] for i in range(1,6)) for h in stabilize}
    if types!=min(tw):continue
    weight=len(set(family))*len(tw)
    degrees=tuple(x[0] for x in types)
    if CENTER==4 and any(types[i-1]!=(9,3) for i in (2,3,4)):continue
    rules=[]
    for v in range(1,6):
     d0=degrees[v-1]-3-sum(v in e for e in J) # 7 - (central edge + 2 ring edges + chord degree)
     rules.append([dict(zip(seats[v],b)) for b in compositions(d0,len(seats[v]))])
    for L in product(*rules):
     D={a:b for M in L for a,b in M.items()};G,F,C=patch(R,D,fill,degrees)
     M0=sum(1<<v for v in F[0]-({C[4]} if CENTER==4 else set()))
     print(len(G), k, *(m for d,m in types), M0, *([weight] if os.environ.get("WEIGHTED") else []))
     for u, adj in enumerate(G):
      print(sum(1<<i for i in range(6) if u in F[i]),len(adj),*sorted(adj))
