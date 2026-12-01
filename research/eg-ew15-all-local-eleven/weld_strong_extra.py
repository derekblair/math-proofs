from functools import lru_cache
from itertools import combinations,accumulate
from triple import A as ALLOWED
from pair_models import solve,face,get_graph,edge,RIM,palette
import sys
def test(G,F,extra=()):
 B=tuple(accumulate((0,)+G[:-1]))
 Q=tuple((i%15,r,f) for i,r,f in zip(B,G,F) if f)
 def emap(fn):
  return tuple(sorted(tuple(sorted((15+fn(a-15)%15,15+fn(b-15)%15))) for a,b in extra))
 Q1=[(tuple(sorted(((i+j)%15,r,f) for i,r,f in Q)),emap(lambda x:x+j)) for j in {(-i)%15 for i,r,f in Q}]
 Q2=[(tuple(sorted(((j-i-r)%15,r,f) for i,r,f in Q)),emap(lambda x:j-x)) for j in {(i+r)%15 for i,r,f in Q}]
 key=min(Q1+Q2) if Q else ((),())
 ans,visited=query(*key)
 return ans,visited

@lru_cache(maxsize=50000)
def query(Q,extra):
 fs={j:face(i,r,f,30+7*j) for j,(i,r,f) in enumerate(Q)}
 er=RIM+[e for z in fs.values() for e in edge(z)]
 present={u for w in fs.values() for u in w}
 er += [(a,b) for a,b in extra if a in present and b in present]
 D=[]
 for j,k in combinations(fs,2):
  i,r,f=Q[j];a,q,h=Q[k];d=(a-i)%15
  rr=solve(r,f,d,q,h)
  if rr is None:return False,0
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
  if C is None:
   # This is a residual of our witness-guided branching, not an ambient model.
   return True
  vertices=set(C);branches=set()
  for j,k,opts in usable:
   for m in opts:
    if not any(z[a]!=z[b] and z[a] in vertices and z[b] in vertices for a,b in m):continue
    branches.add(norm(z,m))
  return any(search(q) for q in sorted(branches))
 ans=search(tuple(range(136)))
 return ans,search.cache_info().currsize
if __name__=='__main__':
 for l in sys.stdin:
  k,g,f=l.split()
  G=tuple(map(int,g));F=tuple(10 if a=='X' else int(a) for a in f)
  print(k,g,f,*test(G,F),flush=True)
