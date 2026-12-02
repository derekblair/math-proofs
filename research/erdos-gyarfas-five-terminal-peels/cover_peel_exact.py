from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations,product,combinations_with_replacement
from scout3 import D
from quartet import fits
from cap5 import matrices

@dataclass(frozen=True)
class Item:
 i:int
 V:tuple
 W:tuple # arm lengths from V to virtual hub; empty means direct chord
 K:tuple # possible strict power-ear intervals, or chord interval
 stem:int=0
 split:tuple=()

def catalog(S, roots):
 L=S[-1];gap={L-l for l in S}
 items=[]
 def add(V,W,K,stem=0,split=()):
  if roots and not any(a<=i<b for a,b in K for i in roots):return
  items.append(Item(len(items),tuple(V),tuple(W),tuple(K),stem,split))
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
 return items

def search(S, pcap, roots):
 controls=False;required=None
 L=S[-1];gap={L-x for x in S}
 gapM=[0]*L;idx=0
 for T in combinations_with_replacement(range(L),pcap):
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
  G=[{} for _ in range(L+1+2*len(C))]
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
   else:
    R=L+1+2*it.i
    E=[(v,R+(it.stem!=0 and i not in it.split),w) for i,(v,w) in enumerate(zip(U,it.W))]
    if it.stem:E.append((R,R+1,it.stem))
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
   U=it.V;R=L+1+2*it.i
   E=[(U[0],U[1])] if not it.W else [(v,R+(it.stem!=0 and i not in it.split)) for i,v in enumerate(U)]
   if it.stem:E.append((R,R+1))
   for u,v in E:del G[u][v];del G[v][u]
   for u in U:active[u]-=1
  def allowed(it):
   return it not in sel and all(compatible(min(it.i,t.i),max(it.i,t.i)) for t in sel)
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
  # Force the literal length-two witness by fixing the one common neighbor.
  # If it falls outside P, exact degree2 at both portals pins those two
  # attachment neighbors, so the virtual tree has an actual (0,L) ear of length2.
  from itertools import chain
  anchors=[]
  for it in I:
   if it.W and 0 in it.V and L in it.V and any(u==0 and v==L and w==2 for u,v,w in P[it.i]):
    anchors.append([it])
  chords={it.V:it for it in I if not it.W}
  for w in range(1,L):
   pairs=[p for p in [(0,w),(w,L)] if p[1]-p[0]>1]
   if all(p in chords for p in pairs):anchors.append([chords[p] for p in pairs])
  for anchor in anchors if S[0]==2 else [[]]:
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
 from peel_spectra import profiles
 from cap5 import cap
 from gap_union5 import cut
 import sys
 k=int(sys.argv[1])
 for T in profiles(k):
  S=tuple(x-k for x in T)
  if S[-1]+1>cap(S) or (k==3 and S[-1]+1>cut(S)):continue
  assert not matrices(tuple(sorted(S[-1]-x for x in S)),5)
  p=p_for(S)
  r,n=search(S,p,())
  print(S,p,r,n,flush=True)
