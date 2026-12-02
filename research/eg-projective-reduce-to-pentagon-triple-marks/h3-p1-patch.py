from itertools import combinations,product
from collections import Counter,defaultdict
import json, gzip, base64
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
 assert [len(F[v]) for v in range(7)]==[6,5,5,5,5,5,5]
 return [Q[i] for i in range(vid)],F,C
stats=Counter();bad=[]
for J,out in json.loads(gzip.decompress(base64.b64decode(open('h3-p1-regions.json.gz.b64','rb').read()))):
 R=[(0,i,i%6+1) for i in range(1,7)]+out
 forced=set(range(6))
 options=[i for i,r in enumerate(R) if i not in forced and len(r)==3]
 for t in range(len(options)+1):
  for choice in combinations(options,t):
   fill=forced|set(choice)
   seats={v:[(i,j) for i,r in enumerate(R) if i not in fill for j,x in enumerate(r) if x==v] for v in range(1,7)}
   rules=[]
   for v in range(1,7):
    d0=2-sum(v in e for e in J)
    rules.append([dict(zip(seats[v],z)) for z in compositions(d0,len(seats[v]))])
   for P in product(*rules):
    D={a:b for M in P for a,b in M.items()};G,F,C=patch(R,D,fill)
    M=sum(1<<C[i] for i in (0,2,4))
    assert all(sum(M>>x&1 for x in F[i])==(3 if i==0 else 1) for i in range(7))
    stats[len(J),'patch']+=1
    if all(not target(d,(m&M).bit_count()) for m,d in cycles(G)):
     stats[len(J),'surv']+=1
     bad.append((J,R,sorted(fill),list(D.items()),G,M))
print(stats,'survivors',len(bad))
assert not bad
assert sum(v for (n,k),v in stats.items() if k=='patch')==1
