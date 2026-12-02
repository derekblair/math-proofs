from ctypes import CDLL,c_bool
from pathlib import Path
PC=CDLL(str(Path(__file__).with_name('path_backend5.so').resolve()))
PC.pc_cycle.restype=c_bool
PC.pc_portal.restype=c_bool
PC.pc_init.restype=None
PC.pc_add.restype=None
PC.pc_remove.restype=None
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations,product,combinations_with_replacement
from scout3 import D
from quartet import fits
from cap5 import matrices
from analytic_high import reason
from five_tree import positioned5,P5

@dataclass(frozen=True)
class Item:
 i:int
 V:tuple
 W:tuple # arm lengths from V to virtual hub; empty means direct chord
 K:tuple # possible strict power-ear intervals, or chord interval
 stem:int=0
 split:tuple=()
 extra:tuple=()
 metrics:tuple=()

def catalog(S, roots):
 L=S[-1];gap={L-l for l in S}
 items=[]
 def add(V,W,K,stem=0,split=(),extra=(),metrics=()):
  if roots and not any(a<=i<b for a,b in K for i in roots):return
  items.append(Item(len(items),tuple(V),tuple(W),tuple(K),stem,split,extra,metrics))
 for a,b in combinations(range(L+1),2):
  span=b-a
  if span>1 and span-1 in gap and not D(span+1):
   add((a,b),(),((a,b),))
  for d in gap-{0}:
   k=span-d
   if k==2 or D(k):
    if a==0 and b==L:continue
    if any(span-g<2 or D(2*span-g) for g in gap):continue
    add((a,b),(1,k-1),((a,b),))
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
 if max(gap)>=4:
  # Generate by power-ear locus rather than scanning all quartets.
  seen=set()
  for a,b in combinations(range(L+1),2):
   span=b-a
   if not any(d>0 and (span-d==2 or D(span-d)) for d in gap):continue
   for c,d in combinations((x for x in range(L+1) if x not in (a,b)),2):
    V=tuple(sorted((a,b,c,d)))
    if V in seen:continue
    seen.add(V)
    J=list(combinations(range(4),2))
    P=[(x,y,V[y]-V[x]) for x,y in J]
    for matrix in matrices(tuple(sorted(gap)),4):
     E=[z-d for (_,_,z),d in zip(P,matrix)]
     if any(k<2 or D(k+z) for k,(_,_,z) in zip(E,P)):continue
     K=tuple((V[x],V[y]) for (x,y,z),j,k in zip(P,matrix,E) if j>0 and (k==2 or D(k)))
     if not K:continue
     for arm,stem,split in fits(zip(J,(k-2 for k in E))):
      add(V,tuple(1+x for x in arm),K,stem,split)
 for V,E,K,arcs in positioned5(L,gap):
  for a in range(L-V[-1]+1):
   U=tuple(a+j for j in V)
   add(U,(1,),[(U[i],U[j]) for i,j in K],extra=arcs,metrics=tuple(E))
 return items

def search(S, pcap, roots, hidx):
 controls=False;required=None
 L=S[-1];gap={L-x for x in S}
 gapM=[0]*L;idx=0
 if pcap>=3:
  gapM=[1]*L;idx=1
 for T in combinations_with_replacement(range(L),pcap) if pcap<3 else ():
  for x in T:gapM[x]|=1<<idx
  idx+=1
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
  if it.extra:return tuple((it.V[i],it.V[j],w) for (i,j),w in zip(P5,it.metrics))
  if not it.W:
   u,v=it.V;return ((u,v,1),)
  if len(it.V)==2:
   u,v=it.V;return tuple((u,v,v-u-g) for g in gap)
  return tuple((it.V[a],it.V[b],it.W[a]+it.W[b]+(it.stem if ((a in it.split)!=(b in it.split)) else 0)) for a,b in combinations(range(len(it.V)),2))
 P=[profile(it) for it in C]
 @lru_cache(maxsize=100000)
 def compatible(i,j):
  A=C[i];B=C[j]
  if A.W and B.W and len(A.V)==len(B.V)==2:return False
  I={0,1,L,L-1}
  for it in (A,B):
   if not it.W and L in it.V:I.update(it.V)
  if hidx>=5:I.add(2) # outward neighbor of x, unused by its triangle
  else:
   for it in (A,B):
    if not it.W and 1 in it.V:I.update(it.V)
  if I.intersection(A.V).intersection(B.V):return False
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
  G=[{} for _ in range(L+1+3*len(C))]
  active=[0]*(L+1);sel=[];tested=set()
  PC.pc_init(len(G),L,*S)
  for a in range(L):
   G[a][a+1]=G[a+1][a]=1;PC.pc_add(a,a+1,1)
  def portal_bad():return PC.pc_portal()
  def edge_cycle(u,v,w):return PC.pc_cycle(u,v,w)
  def edge_list(it):
   U=it.V;R=L+1+3*it.i
   if not it.W:return [(U[0],U[1],1)]
   if it.extra:
    def node(i):return U[i] if i<5 else R+i-5
    return [(node(u),node(v),w) for u,v,w in it.extra]
   E=[(v,R+(it.stem!=0 and i not in it.split),w) for i,(v,w) in enumerate(zip(U,it.W))]
   if it.stem:E.append((R,R+1,it.stem))
   return E
  def add(it):
   U=it.V
   if hidx in U and active[hidx]>=2:return False
   if hidx>=5 and active[hidx-1]+(hidx-1 in U)>=2 and active[hidx+1]+(hidx+1 in U)>=2:return False
   E=edge_list(it)
   added=[]
   for u,v,w in E:
    assert v not in G[u]
    if edge_cycle(u,v,w):
     for p,q in added:del G[p][q];del G[q][p];PC.pc_remove(p,q)
     return False
    G[u][v]=G[v][u]=w;PC.pc_add(u,v,w)
    added.append((u,v))
   if portal_bad():
    for u,v,w in E:del G[u][v];del G[v][u];PC.pc_remove(u,v)
    return False
   for u in U:active[u]+=1
   sel.append(it)
   return True
  def restore(it):
   sel.pop();U=it.V
   for u,v,w in edge_list(it):del G[u][v];del G[v][u];PC.pc_remove(u,v)
   for u in U:active[u]-=1
  def allowed(it):
   return it not in sel and all(compatible(min(it.i,t.i),max(it.i,t.i)) for t in sel)
  def go(H):
   nonlocal nodes
   K=tuple(sorted(it.i for it in sel))
   if K in tested:return False
   tested.add(K);nodes+=1
   V=[v for v in targets if active[v]<(2 if v==hidx else 1)]
   if not V:
    print('SURVIVES',S,host,sel,flush=True)
    return True
   # Compute all locally allowable candidates for most constrained vertex.
   best=[];live={}
   for v in V:
    ok=[]
    for it in choices[v]:
     if it.i not in live:
      good=bool(H&kmask(it.K)) and allowed(it) and add(it)
      if good:restore(it)
      live[it.i]=good
     if live[it.i]:ok.append(it)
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
  needed={(0,hidx)} | ({(1,hidx)} if hidx>=5 else set())
  forced=[it for it in I if not it.W and it.V in needed]
  assert len(forced)==len(needed)
  for anchor in [forced]:
   H=initial;ok=True;done=[]
   for it in anchor:
    if not H&kmask(it.K) or not allowed(it) or not add(it):ok=False;break
    H&=kmask(it.K);done.append(it)
   if ok and go(H):return True,nodes
   for it in reversed(done):restore(it)
 return False,nodes
def p_for(S):
 gap=set(S[-1]-x for x in S)
 for k in range(4,0,-1):
  for E in combinations_with_replacement(sorted(gap-{0}),k):
   V={0}
   for x in E:V|={x+y for y in V}
   if V<=gap:return k

if __name__=='__main__':
 import sys
 for line in sys.stdin:
  S=tuple(map(int,line.split()));p=p_for(S)
  L=S[-1];g={L-v for v in S}
  for j in ([2] if 1 in g else [])+[j for j in range(5,L) if j-1 in g and j-2 in g and not D(j) and not D(j+1)]:
   R=reason(S,j)
   if R:print(S,j,p,R,0,flush=True);continue
   r,n=search(S,p,(),j)
   print(S,j,p,r,n,flush=True)
