from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations,product
from scout3 import D
from quartet import fits
from odd_deficit import matrices

@dataclass(frozen=True)
class Item:
 i:int
 V:tuple
 W:tuple # arm lengths from V to virtual hub; empty means direct chord
 K:tuple # possible strict power-ear intervals, or chord interval
 stem:int=0
 split:tuple=()
 chain:tuple=()

def catalog(S,roots=()):
 L=S[-1];gap=sorted({L-l for l in S})
 items=[]
 def add(V,W,K,stem=0,split=(),chain=()):
  if roots and not any(a<=r<b for a,b in K for r in roots):return
  items.append(Item(len(items),tuple(V),tuple(W),tuple(K),stem,split,chain))
 options=[[] for i in range(L+1)]
 for span in range(1,L+1):
  options[span]=[(span-d-2,d>0 and (span-d==2 or D(span-d))) for d in gap if span-d>=2 and not D(2*span-d)]
  for a in range(L-span+1):
   b=a+span
   if span>1 and span-1 in gap and not D(span+1):add((a,b),(),((a,b),))
   for x,is_power in options[span]:
    if is_power:add((a,b),(1,x+1),((a,b),))
 # Enumerate translation classes of tree triples. Eliminate local dyadic
 # cycles before constructing catalog entries, as the weighted checker did.
 for u in range(1,L):
  for v in range(1,L-u+1):
   w=u+v
   if not any(f for span in (u,v,w) for _,f in options[span]):continue
   for (l,f),(r,h),(m,g) in product(options[u],options[v],options[w]):
    if not(f or g or h) or (l+r+m)%2:continue
    tri=(l+m-r,l+r-m,m+r-l)
    if min(tri)<0:continue
    W=tuple(1+x//2 for x in tri)
    for a in range(L-w+1):
     b,c=a+u,a+w
     K=tuple((x,y) for x,y,is_power in ((a,b,f),(a,c,g),(b,c,h)) if is_power)
     add((a,b,c),W,K)
 # A quartet has one of finitely many deficit matrices; enumerate the
 # three successive contact gaps, then translate its exact tree.
 if max(gap)>=4:
  J=list(combinations(range(4),2))
  for matrix in matrices(tuple(gap[1:])):
   for u in range(1,L-1):
    if u-matrix[0]<2 or D(2*u-matrix[0]):continue
    for v in range(1,L-u):
     if v-matrix[3]<2 or D(2*v-matrix[3]) or u+v-matrix[1]<2 or D(2*(u+v)-matrix[1]):continue
     for x in range(1,L-u-v+1):
      V=(0,u,u+v,u+v+x);spans=[V[j]-V[i] for i,j in J]
      E=[z-d for z,d in zip(spans,matrix)]
      if any(k<2 or D(k+z) for k,z in zip(E,spans)):continue
      K0=[(i,j) for (i,j),d,k in zip(J,matrix,E) if d>0 and (k==2 or D(k))]
      if not K0:continue
      for arm,stem,split in fits(zip(J,(k-2 for k in E))):
       W=tuple(1+y for y in arm)
       for a in range(L-V[-1]+1):
        U=tuple(a+y for y in V)
        add(U,W,[(U[i],U[j]) for i,j in K0],stem,split)
 if 6 in gap:
  for V in combinations(range(L+1),5):
   I=tuple((a,b,V[b]-V[a]-2*(b-a-1)) for a,b in combinations(range(5),2))
   if not all(w>=2 and V[b]-V[a]-w in gap and not D(V[b]-V[a]+w) for a,b,w in I): continue
   K=tuple((V[a],V[b]) for a,b,w in I if V[b]-V[a]>w and (w==2 or D(w)))
   if K:add(V,(1,)*5,K,chain=tuple(V[i+1]-V[i]-2 for i in range(4)))
 return items
def search(S, *, controls=False, required=None, roots=(), gap_sets=()):
 L=S[-1];gap={L-x for x in S}
 assert bool(roots)!=bool(gap_sets)
 if roots: gap_sets=[(x,) for x in roots]
 roots=tuple(sorted({x for g in gap_sets for x in g}))
 gapM=[0]*L
 for idx, g in enumerate(gap_sets):
  for x in g:gapM[x]|=1<<idx
 idx=len(gap_sets)
 initial=(1<<idx)-1
 @lru_cache(maxsize=100000)
 def kmask(K):
  r=0
  for a,b in K:
   for x in range(a,b): r|=gapM[x]
  return r
 targets=tuple(range(L+1)) if required is None else tuple(required)
 if required is not None and not controls:raise ValueError("partial target only for positive controls")
 ap=len(set(b-a for a,b in zip(S,S[1:])))==1
 C=catalog(S,roots)
 def profile(it):
  if it.chain:
   return tuple((it.V[a],it.V[b],2+sum(it.chain[a:b])) for a,b in combinations(range(5),2))
  if not it.W:
   u,v=it.V;return ((u,v,1),)
  if len(it.V)==2:
   u,v=it.V;return ((u,v,sum(it.W)),)
  return tuple((it.V[a],it.V[b],it.W[a]+it.W[b]+(it.stem if ((a in it.split)!=(b in it.split)) else 0)) for a,b in combinations(range(len(it.V)),2))
 P=[profile(it) for it in C]
 @lru_cache(maxsize=100000)
 def compatible(i,j):
  A=C[i];B=C[j]
  if (0 in A.V and 0 in B.V) or (L in A.V and L in B.V):return False
  for a,b,k in P[i]:
   for c,d,l in P[j]:
    d1=b-a-k;d2=d-c-l
    if b<=c or d<=a:
     if d1+d2 not in gap:return False
    elif a<=c and d<=b:
     if D(2*(b-a)-d1-d2):return False
    elif c<=a and b<=d:
     if D(2*(d-c)-d1-d2):return False
    else:
     ov=min(b,d)-max(a,c)
     if d1+d2-2*ov not in gap or D(2*(max(b,d)-min(a,c))-d1-d2):return False
  return True
 hosts=[None]
 nodes=0
 for host in hosts:
  I=[x for x in C if host is None or any(a<=host<=b for a,b in x.K)]
  choices=[[] for _ in range(L+1)]
  for it in I:
   for v in it.V:choices[v].append(it)
  if any(not choices[v] for v in targets):continue
  G=[{} for _ in range(L+1+5*len(C))]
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
  def item_edges(it):
   U=it.V
   if not it.W:return [(U[0],U[1],1)]
   R=L+1+5*it.i
   if it.chain:
    nodes=[R]
    E=[]
    for w in it.chain:
     if w>0:
      E.append((nodes[-1],nodes[-1]+1,w));nodes.append(nodes[-1]+1)
     else:nodes.append(nodes[-1])
    return E+[(v,w,1) for v,w in zip(U,nodes)]
   E=[(v,R+(it.stem!=0 and i not in it.split),w) for i,(v,w) in enumerate(zip(U,it.W))]
   if it.stem:E.append((R,R+1,it.stem))
   return E
  def add(it):
   U=it.V;E=item_edges(it)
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
   U=it.V
   for u,v,w in item_edges(it):del G[u][v];del G[v][u]
   for u in U:active[u]-=1
  def allowed(it):
   return it not in sel and not ((0 in it.V and active[0]) or (L in it.V and active[L]))
  def go(H):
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
     if H&kmask(it.K) and allowed(it) and add(it):restore(it);ok.append(it)
    if not ok:return False
    if not best or len(ok)<len(best):best=ok
    if len(best)==1:break
   for it in best:
    assert add(it)
    if go(H&kmask(it.K)):return True
    restore(it)
   return False
  possible=set(S)
  if S[0]==1:
   E=[it for it in I if not it.W and it.V==(0,L)]
   if len(E)!=1 or not add(E[0]):continue
  if go(initial):return True,nodes
 return False,nodes
if __name__=='__main__':
 from sys import stdin
 for row in stdin:
  q=list(map(int,row.split()))
  S=tuple(q[:5]);p,cap,n=q[5:8];A=q[8:]
  assert len(A)==p*n
  gs=[tuple(A[j:j+p]) for j in range(0,len(A),p)]
  print(S,*search(S,gap_sets=gs),flush=True)
