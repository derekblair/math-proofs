from functools import lru_cache
from itertools import combinations,accumulate
from triple import A as ALLOWED
from pair_models import solve,face,get_graph,edge,RIM,palette
import sys
from minor import three_port_minor
def cut_crossing(g,order):
 # Internal vertices stay on the cut disk. More than one boundary copy of a
 # C vertex exists, but the original spoke uses the unique breakpoint copy.
 P={x:i for i,x in enumerate(order) if x in g}
 if len(P)<4:return
 H={x:tuple(y for y in sorted(g[x]) if y>=15) for x in g if x>=15}
 def witness(path):
  a,b=sorted((P[path[0]],P[path[-1]]))
  L={x for x in P if a<P[x]<b}
  R=set(P)-L-{path[0],path[-1]}
  F=set(path)
  for x in sorted(L-F):
   todo=[x];parent={x:None}
   for v in todo:
    if v in R:
     Y=[]
     while v is not None:Y.append(v);v=parent[v]
     return path+tuple(Y)
    for w in H[v]:
     if w not in F and w not in parent:parent[w]=v;todo.append(w)
 for a in sorted(P):
  todo=[a];parent={a:None}
  for x in todo:
   if x in P and P[x]>P[a]:
    t=x;Y=[]
    while t is not None:Y.append(t);t=parent[t]
    if len(Y)<=len(H):
     if C:=witness(tuple(Y)):return C
   for y in H[x]:
    if y not in parent:parent[y]=x;todo.append(y)
  def rec(t):
   x=t[-1]
   if x in P and P[x]>P[a]:
    if C:=witness(t):return C
   if len(t)>=6:return
   for y in H[x]:
    if y not in t:
     if C:=rec(t+(y,)):return C
  if C:=rec((a,)):return C

@lru_cache(maxsize=50000)
def query(Q,order=None,use_minor=False):
 assert order is None or (len(order)==15 and set(order)==set(range(15,30)))
 cross_seen=cross_chosen=cross_only=minor_seen=minor_chosen=0
 fs={j:face(i,r,f,30+7*j) for j,(i,r,f) in enumerate(Q)}
 er=RIM+[e for z in fs.values() for e in edge(z)]
 D=[]
 for j,k in combinations(fs,2):
  i,r,f=Q[j];a,q,h=Q[k];d=(a-i)%15
  rr=solve(r,f,d,q,h)
  if rr is None:return False,0,0,0,0,0,0
  def g1(x):return ((x+i)%15 if x<15 else 15+((x-15+i)%15)) if x<30 else x-30+30+7*j
  def g2(x):return ((x+i)%15 if x<15 else 15+((x-15+i)%15)) if x<30 else x-40+30+7*k
  D.append((j,k,tuple(frozenset((g1(x),g2(y)) for x,y in m) for m in rr)))
 def norm(z,m):
  p=list(z)
  for a,b in m:
   x,y=p[a],p[b]
   if x!=y:
    hi,lo=max(x,y),min(x,y)
    p=[lo if j==hi else j for j in p]
  return tuple(p)
 def chord(g):
  def rec(a,b,used,path):
   j=len(path)
   for x in sorted(g[b]):
    if used>>x&1:continue
    if x<15:
     if x<=a:continue
     d=min(x-a,15-x+a)
     if j==1 and d==1:continue
     if d not in ALLOWED[j]:return path+(x,)
    elif j<7:
     if v:=rec(a,x,used|1<<x,path+(x,)):return v
  for a in range(15):
   if v:=rec(a,a,1<<a,(a,)):return v
 def cycle(g):
  def rec(a,b,seen,path):
   j=len(path)
   if j in (4,8,16,32) and a in g[b]:return path
   if j==32:return
   for x in sorted(g[b]):
    if x>a and not seen>>x&1:
     if v:=rec(a,x,seen|1<<x,path+(x,)):return v
  for a in sorted(g):
   if v:=rec(a,a,1<<a,(a,)):return v
 @lru_cache(None)
 def search(z):
  nonlocal cross_seen,cross_chosen,cross_only,minor_seen,minor_chosen
  if any(z[i]!=i for i in range(30)):return False
  if any(len({z[x] for x in w})!=len(w) for w in fs.values()):return False
  zz={j:{z[x] for x in w} for j,w in fs.items()}
  sds={j:{frozenset((z[x],z[y])) for x,y in edge(w)} for j,w in fs.items()}
  rev={j:{z[x]:x for x in w} for j,w in fs.items()}
  usable=[]; forced=set()
  for j,k,opts in D:
   U=zz[j]&zz[k]
   if len(U)>2 or (len(U)==2 and frozenset(U) not in sds[j]&sds[k]):return False
   # All equalities already imposed across a pair must belong to its exact actual model.
   needs={(rev[j][x],rev[k][x]) for x in U if rev[j][x]!=rev[k][x]}
   if needs:opts=tuple(m for m in opts if needs<=m)
   if not opts:return False
   if len(opts)==1:
    forced.update((a,b) for a,b in opts[0] if z[a]!=z[b])
   if any(opts):usable.append((j,k,opts))
  if forced:return search(norm(z,sorted(forced)))
  g=get_graph([(z[a],z[b]) for a,b in er])
  # Degree may decrease after additional welds. Do not reject a temporary >3:
  # passed gluing already identifies every shared edge and its endpoints, but a
  # non-linking additional face might still merge other neighbors. Skip this prune.
  if g is None:
   g={}
   for a,b in er:
    x,y=z[a],z[b]
    if x==y:return False
    g.setdefault(x,set()).add(y);g.setdefault(y,set()).add(x)
  # An exterior chord in an intermediate quotient can also lose injectivity.
  # Therefore the chord palette is only applied at a leaf, never here.
  C=next((tuple(sorted(g[a]))[:4] for a in sorted(g) if len(g[a])>3),None) or chord(g) or cycle(g)
  def options(W):
   V=set(W);bs=set()
   for j,k,opts in usable:
    for m in opts:
     if any(z[a]!=z[b] and z[a] in V and z[b] in V for a,b in m):
      bs.add(norm(z,m))
   return bs
  branches=options(C) if C else None
  if order is not None and (branches is None or len(branches)>0):
   if X:=cut_crossing(g,order):
    cross_seen+=1;checks=options(X)
    if C is None:cross_only+=1
    if branches is None or len(checks)<len(branches):
     cross_chosen+=1
     branches=checks
  if use_minor and (branches is None or len(branches)>0):
   # These are exactly the genuine first-layer spoke endpoint labels.
   if X:=three_port_minor(g,range(15,30)):
    minor_seen+=1;checks=options(X)
    if branches is None or len(checks)<len(branches):
     minor_chosen+=1;branches=checks
  if branches is None:return True
  return any(search(q) for q in sorted(branches))
 ans=search(tuple(range(136)))
 return ans,search.cache_info().currsize,cross_seen,cross_chosen,cross_only,minor_seen,minor_chosen
