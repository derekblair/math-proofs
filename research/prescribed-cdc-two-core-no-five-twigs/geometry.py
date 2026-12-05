#!/usr/bin/env python3
"""Color and inspect literal tree edge paths, independently of the ranked recurrence."""
from itertools import combinations
from functools import cache
@cache
def shapes(I):
 if len(I)==1:return [I[0]]
 return [(a,b) for j in range(1,len(I)) for a in shapes(I[:j]) for b in shapes(I[j:])]
def witnesses(T):
 edges=[(0,1)]
 leaf={}
 children={}
 def build(t,x):
  if isinstance(t,int):leaf[x]=t;return
  for u in t:
   j=len(edges)+1;children.setdefault(x,[]).append(j);edges.append((x,j));build(u,j)
 build(T,1)
 C={1:1}
 def opts(x):
  if x>len(edges):
   G={i:[] for i in range(1,len(edges)+1)}
   for a,b in edges:
    if C[b]!=1:G[a].append(b);G[b].append(a)
   paths=set();visited=set()
   for i in leaf:
    if not G[i] or i in visited:continue
    p=i;a=G[i][0];visited.add(i)
    while len(G[a])==2:
     p,a=a,next(z for z in G[a] if z!=p)
    assert a in leaf and a!=i
    visited.add(a)
    z=tuple(sorted((leaf[i],leaf[a])))
    if z[0]!=z[1]:paths.add(z)
   yield paths
   return
  if x not in children:yield from opts(x+1);return
  a,b=children[x];u,v=[j for j in [1,2,3] if j!=C[x]]
  for y,z in ((u,v),(v,u)):
   C[a]=y;C[b]=z;yield from opts(x+1)
 return list(opts(1))
n=0
for t in shapes(tuple(range(6))):
 W=witnesses(t)
 assert any(len(p)>=2 for p in W)
 for k in (1,2,3):
  for c in combinations(range(6),k):
   q=set(c)
   assert any(len(p)>=2 and any((x in q)!=(y in q) for x,y in p) for p in W)
   n+=1
assert max(map(len,witnesses(((0,1),(2,3)))))==1
assert max(map(len,witnesses((0,(1,(2,3))))))==2
print(n,"actual six-leaf colouring/partition tests plus two literal support-four controls")
def coalesce(e,f):
 p=list(range(6))
 for x,y in [e,f]:
  a=p[x];b=p[y];p=[a if z==b else z for z in p]
 return p
from itertools import product
m=0
for t in shapes(tuple(range(6))):
 W=witnesses(t)
 for i in range(6):
  for a,b in combinations([j for j in range(6) if j!=i],2):
   def good(q):
    return q[a]!=q[b] and sum(v==q[i] for v in q)>1
   assert any(good(coalesce(x,y)) for row in W for x,y in combinations(row,2));m+=1
T=((((5,4),3),0),(2,1))
def excessive(p):
 A={p[1],p[2]};B={p[3],p[4],p[5]}
 return len(A|B)==4 and (A&B or len(A)!=2 or len(B)!=2)
assert not any(excessive(coalesce(x,y)) for W in witnesses(T) for x,y in combinations(W,2))
X=((0,1),((2,3),(4,5)));Y=((2,3),(4,5))
assert max(map(len,witnesses(X)))==2 and max(map(len,witnesses(Y)))==1
print(m,"literal omit-one/avoid-one pair checks; overly strong overlap gate and support-four limits verified")
