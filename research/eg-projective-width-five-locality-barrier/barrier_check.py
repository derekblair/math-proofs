from collections import Counter,deque
from itertools import combinations
from sys import setrecursionlimit
setrecursionlimit(10000)
def edge(a,b):return (a,b) if a<b else (b,a)
def cyclic(W):return zip(W,W[1:]+W[:1])
def cert_3(G):
 n=len(G)
 for ban in range(n):
  root=1 if ban==0 else 0
  d=[0]*n; low=[0]*n; order=0
  def dfs(v,p):
   nonlocal order
   order+=1;d[v]=low[v]=order;children=0
   for u in G[v]:
    if u==ban:continue
    if not d[u]:
     children+=1
     if not dfs(u,v) or p>=0 and low[u]>=d[v]:return False
     low[v]=min(low[v],low[u])
    elif u!=p:low[v]=min(low[v],d[u])
   return p>=0 or children<=1
  assert dfs(root,-1) and order==n-1
def build(L):
 m=5*(L-1)
 p=list(range(5));u=list(range(5,10));w=list(range(10,15));q=list(range(15,20))
 z=list(range(20,20+m));t=list(range(20+m,20+2*m-2))
 F=[];tree={}
 def add(a,b):tree.setdefault(a,set()).add(b);tree.setdefault(b,set()).add(a)
 for a,b in zip(t,t[1:]):add(a,b)
 add(t[0],z[0]);add(t[0],z[1])
 for i in range(1,len(t)-1):add(t[i],z[i+1])
 add(t[-1],z[-2]);add(t[-1],z[-1])
 assert set(tree)==set(z+t) and all(len(tree[v])==3 for v in t) and all(len(tree[v])==1 for v in z)
 def treepath(a,b,parent=-1):
  if a==b:return [a]
  for v in tree[a]-{parent}:
   p=treepath(v,b,a)
   if p:return [a]+p
  return []
 for i in range(5):
  j=(i+1)%5
  F.append([p[i],p[(i+3)%5],p[j],u[j],w[i],u[i]])
  F.append([w[i],u[j],w[j],q[j],*reversed(z[i*(L-1):j*(L-1) if j else len(z)]),q[i]])
 for i in range(m):
  j=(i+1)%m
  path=treepath(z[j],z[i])
  assert path[0]==z[j] and path[-1]==z[i]
  corner=[q[j//(L-1)]] if j%(L-1)==0 else []
  F.append([z[i],*corner,*path[:-1]])
 return p,F
def build_one():
 p=list(range(5));u=list(range(5,10));w=list(range(10,15)); t=[15,16,17]
 chains=[(w[0],t[0]),(w[1],t[0]),(w[2],t[1]),(w[3],t[2]),(w[4],t[2]),(t[0],t[1]),(t[1],t[2])]
 A=[set() for _ in range(18)]
 for a,b in chains:A[a].add(b);A[b].add(a)
 def path(a,b,c=-1):
  if a==b:return [a]
  for u in A[a]-{c}:
   q=path(u,b,a)
   if q:return [a]+q
  return []
 F=[]
 for i in range(5):
  j=(i+1)%5
  F.append([p[i],p[(i+3)%5],p[j],u[j],w[i],u[i]])
  F.append([w[i],u[j],*path(w[j],w[i])[:-1]])
 return p,F
def verify(L):
 p,F=build(L) if L else build_one(); E=Counter(); links={}
 for path in F:
  assert len(path)==len(set(path)) and len(path)>=3
  E.update(edge(a,b) for a,b in cyclic(path))
  for j,v in enumerate(path):links.setdefault(v,[]).append(edge(path[j-1],path[(j+1)%len(path)]))
 assert set(E.values())=={2}
 n=len(links);G=[set() for _ in range(n)]
 for a,b in E:G[a].add(b);G[b].add(a)
 assert all(len(row)==3 for row in G)
 for v in range(n):assert sorted(links[v])==sorted(combinations(sorted(G[v]),2))
 for a,b in combinations(F,2):
  ia,ib=set(a),set(b); Q=ia&ib
  if len(Q)<2:continue
  assert len(Q)==2
  q=tuple(sorted(Q))
  assert q in {edge(i,j) for i,j in cyclic(a)} & {edge(i,j) for i,j in cyclic(b)}
 assert n-len(E)+len(F)==1
 cert_3(G)
 m=5*(L-1)
 deep=(21,22,20+m+1,20+m) if L else (10,6,11,15)
 assert all(b in G[a] for a,b in cyclic(deep))
 # An independent cohomology witness and exact shortest lifted odd return.
 pos={e:i for i,e in enumerate(E)}
 rows={}
 for face,rhs in [*((f,0) for f in F),( [p[i] for i in (0,2,4,1,3)],1)]:
  v=sum(1<<pos[edge(a,b)] for a,b in cyclic(face))
  while v:
   bit=v&-v
   if bit not in rows:rows[bit]=(v,rhs);break
   x,y=rows[bit];v^=x;rhs^=y
  if not v:assert rhs==0
 M=0
 for bit,(v,rhs) in sorted(rows.items(),reverse=True):
  if (v&M).bit_count()%2!=rhs:M|=bit
 T=[[(u, (M>>pos[edge(v,u)])&1) for u in G[v]] for v in range(n)]
 def odd(s):
  Q=deque([(s,0,0)]);seen={(s,0)}
  while Q:
   v,i,d=Q.popleft()
   if (v,i)==(s,1):return d
   for u,b in T[v]:
    k=(u,i^b)
    if k not in seen:seen.add(k);Q.append((*k,d+1))
  raise AssertionError
 assert min(odd(s) for s in range(n))==5
 odd5=set()
 for a in range(n):
  def visit(v,w,b):
   if len(w)==5:
    if w[1]<v and a in G[v] and (b^((M>>pos[edge(a,v)])&1)):
     odd5.add(w)
    return
   for u,h in T[v]:
    if u>a and u not in w:visit(u,w+(u,),b^h)
  visit(a,(a,),0)
 assert odd5=={tuple(p[i] for i in (0,2,4,1,3))}
 radius=2 if L else 1
 ball=set(p)
 for _ in range(radius):ball|=set().union(*(G[v] for v in ball))
 assert len(ball)==(15 if L else 10) and not set(deep)<=ball
 lens=set()
 for a in sorted(ball):
  def explore(v,seen):
   if len(seen)>=3 and a in G[v]:lens.add(len(seen))
   for u in G[v]&ball-seen:
    if u>a:explore(u,seen|{u})
  explore(a,{a})
 assert not any(j>=4 and not(j&(j-1)) for j in lens)
 print('Rings',2 if L else 1,'L',L,'V/E/F',n,len(E),len(F),
       'unique essential 5-cycle, cubic/3connected/polyhedral;',
       'radius',radius,'ball',len(ball),'unique lengths',sorted(lens),'deep four-cycle')
for L in (0,32,64):verify(L)
# Exhaust all linear forms of the selected two collars, with weights only on
# the five inner core-ring arcs; all other selected edges are unit.
E={}
for i in range(5):
 for a,b in ((i,(i+2)%5),(i,5+i),(5+i,10+i),(10+i,5+(i+1)%5),(10+i,15+i)):
  E[edge(a,b)]=0
 E[edge(15+i,15+(i+1)%5)]=1<<i
A=[{v if u==i else u for u,v in E if i in (u,v)} for i in range(20)]
W=set()
for a in range(20):
 def search(path,k,m):
  x=path[-1]
  if len(path)>=3 and a in A[x] and path[1]<x:
   j=E[edge(a,x)];W.add((m|j,k+(j==0)))
  for y in A[x]:
   if y>a and y not in path:
    j=E[edge(x,y)];search((*path,y),k+(j==0),m|j)
 search((a,),0,0)
def power(x):return x>=4 and not(x&(x-1))
assert len(W)==294
assert all(not power(k) for m,k in W if m==0)
assert {(m,k) for m,k in W if k==0}=={(31,0)}
assert max(k for m,k in W if m)>0 and max(k for m,k in W if m)<32
assert all(not power(m.bit_count()*L+k) for L in (32,64) for m,k in W)
print('Two-collar linear forms',len(W),'all positive constants below 32, sole pure weighted cycle uses all 5 arcs')
