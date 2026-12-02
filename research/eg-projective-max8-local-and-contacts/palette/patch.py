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
 assert [len(F[v]) for v in range(6)]==[5,*degrees]
 assert F[0]=={C[i] for i in range(5)}
 return [Q[i] for i in range(vid)],F
stats=Counter();bad=[]
for J,R in json.load(open('regions.json')):
 k=len(J)
 R=[(0,i,i%5+1) for i in range(1,6)]+R
 forced=set(range(5))
 more=[i for i,r in enumerate(R) if i not in forced and len(r)==3]
 for t in range(len(more)+1):
  for choice in combinations(more,t):
   fill=forced|set(choice)
   seats={v:[(i,j) for i,r in enumerate(R) if i not in fill for j,x in enumerate(r) if x==v] for v in range(1,6)}
   for degrees in product((7,8),repeat=5):
    rules=[]
    for v in range(1,6):
     d0=degrees[v-1]-3-sum(v in e for e in J) # 7 - (central edge + 2 ring edges + chord degree)
     rules.append([dict(zip(seats[v],b)) for b in compositions(d0,len(seats[v]))])
    for L in product(*rules):
     D={a:b for M in L for a,b in M.items()};G,F=patch(R,D,fill,degrees)
     stats[k,'patch']+=1
     C=sorted(cycles(G),key=lambda x:x[1])
     M0=sum(1<<v for v in F[0])
     ids=sorted(set(range(len(G)))-F[0],key=lambda v:-sum(v in F[i] for i in range(1,6)))
     fmask=[tuple(i-1 for i in range(1,6) if v in F[i]) for v in ids]
     needs=[11-degrees[i-1]-len(F[i]&F[0]) for i in range(1,6)]
     left=[sum(i in row for row in fmask) for i in range(5)]
     def go(p,m):
      if p==len(ids):
       assert set(needs)<= {0}
       stats[k,'colors']+=1
       if all(not target(d,(b&m).bit_count()) for b,d in C):
        stats[k,'survive']+=1;bad.append((k,degrees,J,R,sorted(fill),[list(x) for x in D.items()],m))
       return
      for j in fmask[p]:left[j]-=1
      if all(needs[j]<=left[j] for j in fmask[p]):go(p+1,m)
      if all(needs[j]>0 for j in fmask[p]):
       for j in fmask[p]:needs[j]-=1
       if all(needs[j]<=left[j] for j in fmask[p]):go(p+1,m|(1<<ids[p]))
       for j in fmask[p]:needs[j]+=1
      for j in fmask[p]:left[j]+=1
     go(0,M0)
print(stats,len(bad))
json.dump(bad,open('bad.json','w'))
assert not bad
assert sum(v for (k,t),v in stats.items() if t=='patch')==25173
assert sum(v for (k,t),v in stats.items() if t=='colors')==3468848
