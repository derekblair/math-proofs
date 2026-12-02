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
   if d==32:return
   for x in G[last]:
    if x>first and not (m>>x)&1:
     dfs(x,m|(1<<x),d+1,sec if d>1 else x)
  dfs(first,1<<first,1,-1)
 return list(F)
e=lambda a,b:tuple(sorted((a,b)))
target=lambda d,m:any(d+m<=x<=d+2*m for x in (4,8,16,32))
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
 assert [len(F[v]) for v in range(len(degrees))]==list(degrees)
 return [Q[i] for i in range(vid)],F,C
