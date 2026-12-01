from itertools import combinations,product
from collections import defaultdict,Counter
import json
K=(8,16,32)
target=lambda d,m:any(d+m<=z<=d+2*m for z in K)
e=lambda a,b:tuple(sorted((a,b)))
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
def build(R,C,full):
 Q=defaultdict(set)
 def add(a,b):
  assert a!=b
  Q[a].add(b);Q[b].add(a)
 orders=defaultdict(dict)
 corners=defaultdict(list)
 nextid=0
 for i,r in enumerate(R):
  if i in full:
   n=nextid;nextid+=1
   for v in r:
    corners[v].append(n)
   for a,b in zip(r,r[1:]+r[:1]):
    orders[e(a,b)][i]=n
   continue
  p=[]
  for a,b in zip(r,r[1:]+r[:1]):
   p.append(nextid);orders[e(a,b)][i]=nextid;nextid+=1
  for j in range(len(r)):
   v=r[j];start=p[j-1];end=p[j];d=C[i,v]
   P=[start]+list(range(nextid,nextid+d-1))+[end];nextid+=d-1
   corners[v]+=P
   for x,y in zip(P,P[1:]):add(x,y)
 for D in orders.values():
  assert len(D)==2
  add(*D.values())
 assert set(Q)==set(range(nextid))
 assert all(len(v) in (2,3) for v in Q.values())
 assert nextid==15+len(full)
 return [sorted(Q[i]) for i in range(nextid)],{i:set(corners[i]) for i in range(5)},orders
sums=Counter();keep=[]
for h,R in enumerate(json.load(open('k5-faces.json'))):
 forced={i for i,r in enumerate(R) if set(r) in ({0,1,2},{0,3,4})}
 assert len(forced)==2
 opt={i for i,r in enumerate(R) if len(r)==3}-forced
 for k in range(len(opt)+1):
  for S in combinations(opt,k):
   fill=forced|set(S)
   nondisk={v:[i for i,r in enumerate(R) if v in r and i not in fill] for v in range(5)}
   ops=[[dict(zip([(idx,v)for idx in li],g)) for g in compositions(3,len(li))] for v,li in nondisk.items()]
   for P in product(*ops):
    G,F,orders=build(R,{k:x for d in P for k,x in d.items()},fill)
    assert all(len(x)==7 for x in F.values())
    sums[h,'patch']+=1
    cs=cycles(G)
    marked=forced.copy() # not same vertex index if prior region unfilled; compute shared endpoint
    marked={next(iter(set(orders[e(0,1)].values())&set(orders[e(0,2)].values()))),next(iter(set(orders[e(0,3)].values())&set(orders[e(0,4)].values())))}
    assert len(marked)==2 and marked<=F[0]
    m0=sum(1<<i for i in marked)
    V=set(range(len(G)))-F[0]
    FF=[sum(1<<i for i in F[t]) for t in range(1,5)]
    for add in range(1<<len(V)):
     m=m0|sum(1<<v for i,v in enumerate(V) if add>>i&1)
     if any((m&f).bit_count()!=4 for f in FF):continue
     sums[h,'colors']+=1
     if all(not target(d,(m&z).bit_count()) for z,d in cs):
      sums[h,'survive']+=1
      keep.append((h,sorted(fill),{f'{i},{j}':x for p in P for (i,j),x in p.items()},[i for i in range(len(G)) if m>>i&1],[d for z,d in cs]))
assert not keep
assert sum(sums[i,'patch'] for i in range(3))==136
assert sum(sums[i,'colors'] for i in range(3))==4976
print(sums,'survivors',len(keep))

