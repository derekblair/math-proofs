"""Independent verifier: geometry from walks; sparse Laurent algebra via exact HNF."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form
import json
D=Path(__file__).resolve().parent
X=((0,0),(1,0),(0,1)); SIX=(0,1,2)*2
Z=(0,0,0)
assert sorted((a-b)%7 for a in (0,1,5) for b in (0,1,5) if a!=b)==list(range(1,7))
def go(v,c):
 s,x,y=v;u,w=X[c];a=1-2*s
 return 1-s,x+a*u,y+a*w
def proj(v):
 s,x,y=v;return s,(x-2*y)%7
def path(w,v):
 a=[v]
 for c in w:a.append(go(a[-1],c))
 return a
def contours(s):
 p=(s,0,0)
 return [(x,y) for x in range(-2,3) for y in range(-2,3)
                  if p in path(SIX,(0,x,y))[:-1]]
H=[contours(s) for s in (0,1)]
assert H==[[(0,0),(1,-1),(1,0)],[(0,-1),(0,0),(1,-1)]]
def ed(w):
 return {frozenset(a) for a in zip(w,w[1:])}
for s in (0,1):
 f=[path(SIX,(0,x,y)) for x,y in H[s]]
 allv=set().union(*map(set,f)); alle=set().union(*map(ed,f))
 assert len(allv)==len(set(map(proj,allv)))==13 and len(alle)==15
 adj={v:[] for v in allv}
 for u,v in map(tuple,alle):adj[u].append(v);adj[v].append(u)
 ctr=(s,0,0); spokes=adj[ctr];branches=[v for v in allv if len(adj[v])==3]
 assert len(spokes)==3 and set(branches)==set([ctr]+spokes)
 arm_records=[]
 for h in spokes:
  for nxt in adj[h]:
   if nxt==ctr:continue
   p=[h,nxt]
   while p[-1] not in spokes:
    assert len(adj[p[-1]])==2
    p.append(next(z for z in adj[p[-1]] if z!=p[-2]))
   assert len(p)==5 and p[-1]!=h
   arm_records.append(frozenset(p))
 assert len(set(arm_records))==3
 assert all(len(ed(u)&ed(v))==1 for u,v in combinations(f,2))
 for A,B in combinations(f,2):
  arcsA=set(zip(A,A[1:]));arcsB=set(zip(B,B[1:]))
  assert not arcsA&arcsB and len(arcsA&{(v,u) for u,v in arcsB})==1

# The seven oriented projected faces form the K7 face adjacency. Their
# shared edge has opposite traversal, and the common incident faces are
# exactly those in the two triads at its endpoints.
F=[tuple(map(proj,path(SIX,(0,r,0)))) for r in range(7)]
for A,B in combinations(F,2):
 assert len(set(A[:-1]))==len(set(B[:-1]))==6
 arcsA=set(zip(A,A[1:]));arcsB=set(zip(B,B[1:]))
 assert not arcsA&arcsB and len(arcsA&{(v,u) for u,v in arcsB})==1

# Standalone flat cover: test the exact 16-word collisions and 8-word exit.
p=path(tuple(map(int,'0101012010201212')),(0,0,0))
q=path(tuple(map(int,'01210202')),(0,0,0))
assert p[-1]==p[0] and q[-1]==(0,-2,-1)
assert len(set(map(proj,q[:-1])))==8 and proj(q[-1])==proj(q[0])
col=[(v[1]-u[1],v[2]-u[2]) for u,v in combinations(p[:-1],2) if proj(u)==proj(v)]
assert col==[(2,1)]*3


# Every lifted local patch is a translation lift of the tested weighted K4.
def int_add(v,w):return tuple(a+b for a,b in zip(v,w))
def neg(v):return tuple(-x for x in v)
def canon(v):return v if next(x for x in v if x)>0 else neg(v)
def dense(basis,v):
 a=list(v)
 for row in reversed(basis):
  j=max(i for i in range(3) if row[i])
  n,r=divmod(a[j],row[j])
  if r:return False
  a=[x-n*y for x,y in zip(a,row)]
 return not any(a)
def dense_hnf(rows):
 if not rows:return ()
 return tuple(tuple(map(int,row)) for row in hermite_normal_form(Matrix(rows).T).T.tolist())
G=((3,0,1,Z),(3,1,1,Z),(3,2,1,Z),(0,1,4,(1,0,0)),(1,2,4,(0,1,0)),(2,0,4,(0,0,1)))
def triad_profile(u,w):
 W=[(u,Z)]; k=0
 assert w and all(a!=b for a,b in zip(w,w[1:]+w[:1]))
 for edge in w:
  a,b,d,trans=G[edge]; k+=d
  j,x=W[-1]
  assert j in (a,b)
  W.append((b if j==a else a,int_add(x,trans if j==a else neg(trans))))
 assert k in (8,16,32) and W[0][0]==W[-1][0]
 C=set()
 for (a,x),(b,y) in combinations(W[:-1],2):
  if a==b:
   z=int_add(x,neg(y)); assert z!=Z
   C.add(canon(z))
 return W[-1][1],sorted(C)

triad=json.loads((D/'triad.json').read_text())
visited=set(); leaf=0
from collections import Counter
local_counts=Counter()
def visit_local(j,B):
 global leaf
 assert triad[j][0]==[list(v) for v in B]
 if j in visited:return
 visited.add(j)
 _,p,ch=triad[j]
 if p is None:
  leaf+=1;assert not ch
  # 2-torsion absent; exactly these hypotheses suffice, no exhaustiveness
  # assumption about the walk enumeration used by the generator.
  assert (dense(B,(1,1,1)) or
          sum(dense(B,e) or dense(B,int_add(e,e))
              for e in ((1,0,0),(0,1,0),(0,0,1)))>=2)
  return
 z,C=triad_profile(*p)
 assert dense(B,z) and all(not dense(B,x) for x in C)
 assert len(C)==len(ch)
 local_counts[sum(G[e][2] for e in p[1])]+=1
 for x,k in zip(C,ch):
  Q=dense_hnf(B+(x,));assert Q!=B
  visit_local(k,Q)
visit_local(0,())
assert len(visited)==len(triad)==35 and leaf==9
print('PASS geometric patches, local weighted K4:',len(visited),'nodes,',leaf,'conditional leaves',dict(sorted(local_counts.items())))

# Distinct neighboring hexes have a shared edge whose endpoints carry two
# triads; all lifted data below first refer to the same unwrapped coordinates.
U=[[frozenset((r+x-2*y)%7 for x,y in H[s]) for r in range(7)] for s in (0,1)]
triples=set(U[0]+U[1]); assert len(triples)==14
third={}
for i,j in combinations(range(7),2):
 v=[]
 for side in U:
  w=[z for z in side if {i,j}<=z];assert len(w)==1
  v.append(next(iter(w[0]-{i,j})))
 assert v[0]!=v[1]
 third[i,j]=tuple(v)
def representative(A):
 return min(tuple(sorted((i+r)%7 for i in A)) for r in range(7))
hist=Counter(); reps=set()
for k in range(8):
 for A in combinations(range(7),k):
  if all((third[i,j][0] in A)==(third[i,j][1] in A) for i,j in combinations(A,2)):
   hist[k]+=1; reps.add(representative(A))
assert hist=={0:1,1:7,2:21,3:21,7:1}
assert reps=={(),(0,),(0,1),(0,2),(0,3),(0,1,2),(0,1,4),(0,2,4),tuple(range(7))}
print('PASS all 128 support masks and 9 translation orbits')

# Construct every directed edge independently (left map and its inverse).
def repr_coord(x,y):
 u,r=divmod(x-2*y,7)
 return r,(u,y)
def plus(v,w):return v[0]+w[0],v[1]+w[1]
def minus(w):return (-w[0],-w[1])
edges={}
for r in range(7):
 for c in range(3):
  a,b=X[c];rr,w=repr_coord(r+a,b)
  lamp=((r,0,c),(0,0)) if c and (w!=(0,0)) else None
  # d=1 HNF: all non-wrapped nonzero marks are interior first-mark tree edges.
  edges[0,r,c]=(1,rr,w,{lamp:1} if lamp is not None else {})
  edges[1,rr,c]=(0,r,minus(w),{(lamp[0],minus(w)):-1} if lamp is not None else {})
assert len(edges)==42
def fmt(d):return tuple(sorted((k,v) for k,v in d.items() if v))
def row_shift(f,w):return tuple((k0,k1) for k0,k1 in sorted((((a,plus(b,w)),v) for (a,b),v in f)))
def dif(f,g):
 C=Counter(dict(f));C.subtract(dict(g));return fmt(C)
def word(s,r,w):
 P=[(s,r,())]
 for c in w:
  u,x,z=P[-1];v,y,h,k=edges[u,x,c]
  nn=Counter(dict(row_shift(z,h)))
  nn.update(k)
  P.append((v,y,fmt(nn)))
 return P

@lru_cache(maxsize=20000)
def hnf(rows):
 cols=sorted(set(k for r in rows for k,v in r))
 if not cols:return ()
 mats=[dict(r) for r in rows]
 mat=Matrix([[d.get(x,0) for d in mats] for x in cols])
 return tuple(tuple((k,int(v)) for k,v in zip(cols,r) if v)
              for r in hermite_normal_form(mat).T.tolist())
def oddspan(rows):
 B=hnf(rows)
 while B:
  coords=sorted({k for R in B for k,v in R});idx={k:i for i,k in enumerate(coords)}
  T={}
  for i,R in enumerate(B):
   a=0
   for k,v in R:
    if v%2:a^=1<<idx[k]
   mask=1<<i
   while a and a.bit_length() in T:
    x,y=T[a.bit_length()];a^=x;mask^=y
   if a:
    T[a.bit_length()]=a,mask
    continue
   v=Counter()
   for j,R in enumerate(B):
    if mask&(1<<j):v.update(dict(R))
   assert all(z%2==0 for z in v.values())
   new=hnf(B+(fmt({k:z//2 for k,z in v.items()}),))
   assert new!=B
   B=new
   break
  else:return B
 return B

def remainder(B,w):
 D=dict(w)
 for R in reversed(B):
  k,z=R[-1];a=D.get(k,0)//z
  if a:
   for u,v in R:D[u]=D.get(u,0)-a*v
 return fmt(D)
def seed(A):
 zero=[]; nonzero=[]
 for s in (0,1):
  for r in range(7):
   q=[]
   for x,y in H[s]:
    vs=path(SIX,(0,r+x,y));assert vs[-1]==vs[0]
    k=vs.index((s,r,0))
    P=word(s,r,SIX[k:]+SIX[:k])
    assert P[0][:2]==P[-1][:2]
    residue=(r+x-2*y)%7;v=P[-1][2]
    (nonzero if residue in A else zero).append(v)
    q.append((residue,v))
   if sum(res in A for res,v in q)>=2:
    v=Counter()
    for res,R in q:v.update(dict(R))
    zero.append(fmt(v))
 return (oddspan(tuple(row_shift(R,(i,j)) for R in zero
         for i in range(-1,2) for j in range(-1,2))),nonzero)
def profile(r,w):
 assert len(w) in (8,16,32) and all(c in (0,1,2) for c in w)
 assert all(a!=b for a,b in zip(w,w[1:]+w[:1]))
 P=word(0,r,w)
 assert P[0][:2]==P[-1][:2]
 C=set()
 for p,q in combinations(P[:-1],2):
  if p[:2]==q[:2]:
   z=dif(p[2],q[2]);assert z
   if z[0][1]<0:z=tuple((k,-v) for k,v in z)
   C.add(z)
 return P[-1][2],sorted(C)
tot=Counter()
for A in sorted(reps-{()}):
 key=''.join(map(str,A))
 J=json.loads((D/('seeded-'+key+'.json')).read_text())
 B,ACT=seed(A)
 known={}
 count=Counter()
 def visit(i,L):
  if i in known:
   assert known[i]==L
   return
  known[i]=L
  q=J[i]
  if q[0]=='inactive':
   assert len(q)==2 and not remainder(L,ACT[q[1]])
   count['inactive']+=1
   return
  (r,j),w,cs=q; assert j==0
  assert r in range(7)
  z,C=profile(r,w)
  assert not remainder(L,z)
  assert len(C)==len(cs) and all(remainder(L,t) for t in C)
  count[str(len(w))]+=1
  for j,R in zip(cs,C):
   z=remainder(L,R)
   Q=oddspan(L+tuple(row_shift(z,s) for s in ((0,0),(-1,0),(1,0),(0,-1),(0,1))))
   assert Q!=L
   visit(j,Q)
 visit(0,B)
 assert len(known)==len(J)
 tot.update(count)
 print('PASS support',key, len(known),dict(sorted(count.items())))
assert sum(tot.values())==230
print('PASS all seeded certificates',sum(tot.values()),dict(sorted(tot.items())))
