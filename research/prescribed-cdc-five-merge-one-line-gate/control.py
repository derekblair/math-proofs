from itertools import combinations
from random import Random
rng=Random(4018)
def shape(ls):
 if len(ls)==1:return ls[0]
 j=rng.randrange(1,len(ls))
 return (shape(ls[:j]),shape(ls[j:]))
def pair_test(trees,i,j):
 graph=[];edges=[];marks={};seen={}
 def new():
  graph.append([]);return len(graph)-1
 def go(t,parent,c,target):
  v=new()
  edges.append(c);k=len(edges)-1
  graph[v].append((parent,k));graph[parent].append((v,k))
  if isinstance(t,int):
   marks[v]=t
   if target is not None:
    assert t==target;seen[parent]=v
    return v
   return
  a,b=t
  def inside(w,x):
   return w==x if isinstance(w,int) else inside(w[0],x) or inside(w[1],x)
  if target is not None:
   assert c!=1
   if inside(a,target):return go(a,v,c^1,target),go(b,v,1,None)
   return go(a,v,1,None),go(b,v,c^1,target)
  k=next(x for x in (1,2,3) if x!=c)
  go(a,v,k,None);go(b,v,c^k,None)
 v=new();r=new();graph[v].append((r,0));graph[r].append((v,0));edges.append(1)
 go(trees[0],r,2,i);go(trees[1],r,3,j)
 W=[];tar=[]
 for v in marks:
  if len(graph[v])==1 and edges[graph[v][0][1]] in (2,3):tar.append(v)
 n=r;prev=-1
 for arm in (2,3):
  u=r;p0=-1
  e=next((y,h) for y,h in graph[u] if edges[h]==arm)
  u,p0,h=e[0],u,e[1];W.append(h)
  while u not in marks:
   [(y,h)]=[(y,h) for y,h in graph[u] if y!=p0 and edges[h]!=1]
   u,p0=y,u;W.append(h)
  assert marks[u]==(i if arm==2 else j)
 def load(cs):
  z=[0]*6
  for v,y in marks.items():z[y]^=cs[graph[v][0][1]]
  assert all(set(cs[h] for _,h in graph[v])=={1,2,3} for v in range(1,len(graph)) if v not in marks)
  return z
 old=load(edges);b=edges.copy()
 for t in W:b[t]^=1
 new=load(b)
 assert [a^z for a,z in zip(old,new)]==[int(m in [i,j]) for m in range(6)]
for r in range(80):
 out=[]
 for k in range(2):
  seq=list(range(6))+[rng.randrange(6) for _ in range(r%12)]
  rng.shuffle(seq)
  out.append(shape(seq))
 for i,j in combinations(range(6),2):pair_test(out,i,j)
print('1,200 actual full forks: requested two open endpoints, proper swap and exact stem-direction split difference checked')
