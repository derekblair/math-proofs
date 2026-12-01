from itertools import combinations,product
from collections import Counter,defaultdict
import json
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
 assert [len(F[v]) for v in range(5)]==list(degrees)
 return [Q[i] for i in range(vid)],F,C
stats=Counter();bad=[]
for J,b,R in json.load(open('regions.json')):
 forced={0,1}
 more=[i for i,r in enumerate(R) if i not in forced and len(r)==3]
 for t in range(len(more)+1):
  for choice in combinations(more,t):
   fill=forced|set(choice)
   seats={v:[(i,j) for i,r in enumerate(R) if i not in fill for j,x in enumerate(r) if x==v] for v in range(5)}
   for degrees in [(7,*x) for x in product((7,8),repeat=4)]:
    rules=[]
    for v in range(5):
     d0=degrees[v]-(4-sum(v in e for e in J))
     rules.append([dict(zip(seats[v],z)) for z in compositions(d0,len(seats[v]))])
    for P in product(*rules):
     D={a:b for M in P for a,b in M.items()};G,F,C=patch(R,D,fill,degrees)
     M0=sum(1<<C[i] for i in range(2))
     stats[len(J),'patch']+=1
     ids=sorted(set(range(len(G)))-F[0],key=lambda v:-sum(v in F[i] for i in range(1,5)))
     fmask=[tuple(i-1 for i in range(1,5) if v in F[i]) for v in ids]
     needs=[11-degrees[i]-sum(M0>>v&1 for v in F[i]) for i in range(1,5)]
     left=[sum(i in row for row in fmask) for i in range(4)]
     C=sorted(cycles(G),key=lambda x:x[1])
     def go(p,m):
      if p==len(ids):
       assert set(needs)<={0}
       stats[len(J),'colors']+=1
       if all(not target(d,(b&m).bit_count()) for b,d in C):
        stats[len(J),'bad']+=1
        bad.append([J,b,R,sorted(fill),list(D.items()),degrees,m])
       return
      for j in fmask[p]:left[j]-=1
      if all(needs[j]<=left[j] for j in fmask[p]):go(p+1,m)
      if all(needs[j]>0 for j in fmask[p]):
       for j in fmask[p]:needs[j]-=1
       if all(needs[j]<=left[j] for j in fmask[p]):go(p+1,m|(1<<ids[p]))
       for j in fmask[p]:needs[j]+=1
      for j in fmask[p]:left[j]+=1
     go(0,M0)
print(stats,'survivors',len(bad))
json.dump(bad,open('bad.json','w'))
assert not bad
assert sum(v for (k,t),v in stats.items() if t=='patch')==72226
assert sum(v for (k,t),v in stats.items() if t=='colors')==19818920
