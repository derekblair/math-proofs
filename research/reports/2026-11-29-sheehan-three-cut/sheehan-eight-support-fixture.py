from random import Random
from itertools import combinations, product

def find_support(n,blue,red,ports):
 E=tuple(sorted(set(blue+red)));adj=[[] for _ in range(n)]
 for i,(u,v) in enumerate(E):
  adj[u].append((v,i));adj[v].append((u,i))
 by={u:tuple(i for i,v in enumerate(ports) if v==u) for u in range(n)}
 tags=set()
 def post(s,t,mask):
  R=list(range(n))
  def root(i):
   while R[i]!=i:i=R[i]
   return i
  for k,(u,v) in enumerate(E):
   if mask>>k&1:continue
   a,b=root(u),root(v)
   if a==b:return
   R[a]=b
  for i,j in product(by[s],by[t]):tags.add(tuple(sorted((i,j))))
 def search(s,u,seen,mask):
  if len(seen)==n:
   if by[u]:post(s,u,mask)
   return
  for v,k in adj[u]:
   if v not in seen:search(s,v,seen|{v},mask|(1<<k))
 for s in range(n):
  if by[s]:search(s,s,{s},0)
 return tags

def edge(x,y):return tuple(sorted((x,y)))
from itertools import permutations

n=8
blue=tuple(edge(x,(x+1)%n) for x in range(n))
red=((0,2),(0,3),(1,5),(4,6))
ports=(1,2,3,4,5,6,7,7)
support=find_support(n,blue,red,ports)
assert set(combinations(range(8),2))-support=={(6,7)}
# Label endpoints of each physical red path (including a singleton).
P=((0,4),(1,2),(3,5),(6,7))
for q in permutations(range(8)):
    cross={(ports[i],ports[q[i]]) for i in range(8)}
    if len(cross)!=8:continue
    Q=tuple(edge(q.index(x),q.index(y)) for x,y in P)
    reach={0}
    while True:
        nxt=reach|{y for x,y in P+Q if x in reach}|{x for x,y in P+Q if y in reach}
        if nxt==reach:break
        reach=nxt
    if len(reach)==8:
        print("27 of 28 supports; red reference glued to a second arm with label map",q)
        break
else:raise AssertionError("no valid reference glue")
