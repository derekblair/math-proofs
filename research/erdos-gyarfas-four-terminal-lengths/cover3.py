from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations,product
from scout3 import D,generate

@dataclass(frozen=True)
class Item:
 i:int
 V:tuple
 W:tuple # arm lengths from V to virtual hub; empty means direct chord
 K:tuple # possible strict power-ear intervals, or chord interval

def catalog(S):
 L=S[-1];gap={L-l for l in S}
 items=[]
 def add(V,W,K):
  items.append(Item(len(items),tuple(V),tuple(W),tuple(K)))
 for a,b in combinations(range(L+1),2):
  span=b-a
  if span>1 and span-1 in gap and not D(span+1):
   add((a,b),(),((a,b),))
  for d in gap-{0}:
   k=span-d
   if k==2 or D(k):add((a,b),(1,k-1),((a,b),))
 for V in combinations(range(L+1),3):
  P=list(combinations(V,2))
  for A in product(gap,repeat=3):
   K=tuple((a,b) for (a,b),d in zip(P,A) if d>0 and (b-a-d==2 or D(b-a-d)))
   if not K:continue
   l,m,r=[b-a-d-2 for (a,b),d in zip(P,A)]
   if min(l,m,r)<0 or (l+m+r)%2:continue
   tri=(l+m-r,l+r-m,m+r-l)
   if min(tri)<0:continue
   add(V,tuple(1+x//2 for x in tri),K)
 return items

def search(S, *, controls=False, required=None):
 L=S[-1]
 targets=tuple(range(L+1)) if required is None else tuple(required)
 if required is not None and not controls:raise ValueError("partial target only for positive controls")
 ap=len(S)==3 and S[2]-S[1]==S[1]-S[0]
 C=catalog(S)
 hosts=range((L+2)//2) if not ap and not controls else [None]
 nodes=0
 for host in hosts:
  I=[x for x in C if host is None or any(a<=host<=b for a,b in x.K)]
  choices=[[] for _ in range(L+1)]
  for it in I:
   for v in it.V:choices[v].append(it)
  if any(not choices[v] for v in targets):continue
  G=[{} for _ in range(L+1+len(C))]
  active=[0]*(L+1);sel=[];tested=set()
  for a in range(L):
   G[a][a+1]=G[a+1][a]=1
  def portal_bad():
   def go(u,S,n):
    if u==L:return n not in possible
    # Stop only via target. All weighted edges positive; overlong detours
    # still checked if they do eventually hit target.
    return any(go(v,S|1<<v,n+w) for v,w in G[u].items() if not (S>>v&1))
   return go(0,1,0)
  def edge_cycle(u,v,w):
   def walk(u,n,seen):
    if u==v:return D(n+w)
    return any(walk(x,n+y,seen|1<<x) for x,y in G[u].items() if not (seen>>x&1))
   return walk(u,0,1<<u)
  def add(it):
   U=it.V;E=[]
   if not it.W:E=[(U[0],U[1],1)]
   else:E=[(v,L+1+it.i,w) for v,w in zip(U,it.W)]
   added=[]
   for u,v,w in E:
    assert v not in G[u]
    if edge_cycle(u,v,w):
     for p,q in added:del G[p][q];del G[q][p]
     return False
    G[u][v]=G[v][u]=w
    added.append((u,v))
   if portal_bad():
    for u,v,w in E:del G[u][v];del G[v][u]
    return False
   for u in U:active[u]+=1
   sel.append(it)
   return True
  def restore(it):
   sel.pop()
   U=it.V;E=[(U[0],U[1])] if not it.W else [(v,L+1+it.i) for v in U]
   for u,v in E:del G[u][v];del G[v][u]
   for u in U:active[u]-=1
  def allowed(it):
   return all(v not in it.V or active[v]==0 for v in (0,L)) and it not in sel
  def go():
   nonlocal nodes
   K=tuple(sorted(it.i for it in sel))
   if K in tested:return False
   tested.add(K);nodes+=1
   V=[v for v in targets if not active[v]]
   if not V:
    print('SURVIVES',S,host,sel,flush=True)
    return True
   # Compute all locally allowable candidates for most constrained vertex.
   best=[]
   for v in V:
    ok=[]
    for it in choices[v]:
     if allowed(it) and add(it):restore(it);ok.append(it)
    if not ok:return False
    if not best or len(ok)<len(best):best=ok
    if len(best)==1:break
   for it in best:
    assert add(it)
    if go():return True
    restore(it)
   return False
  possible=set(S)
  if S[0]==1:
   E=[it for it in I if not it.W and it.V==(0,L)]
   if len(E)!=1 or not add(E[0]):continue
  if go():return True,nodes
 return False,nodes
if __name__=='__main__':
 Z=[]
 for S in generate():
  r,n=search(S);Z.append((S,r,n));print(S,r,n,flush=True)
 result=(len(Z),sum(x[2] for x in Z),sum(x[1] for x in Z))
 print('TOTAL',*result)
 assert result==(82,1716,0),result
