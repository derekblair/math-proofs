"""Standalone geometry and affine rank-one chart checks for the cyclic cube."""
from pathlib import Path
from collections import Counter,deque
from itertools import combinations,product
import json
from functools import lru_cache
from sympy.polys.domains import ZZ
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import hermite_normal_form
D=Path(__file__).resolve().parent

X=((0,0),(1,0),(0,1))
def walk(w,s,r):
 s0=s;r0=r;Z=[(s,r)];x=y=0
 for c in w:
  u,v=X[c];x+=(1-2*s)*u;y+=(1-2*s)*v
  r=(r+(1-2*s)*(2*u+v))%4;s=1-s;Z.append((s,r))
 assert r==(r0+2*x+y)%4 and s==(s0+len(w))%2
 return Z,(x,y)
hexword=(0,1,2)*2
def arcs(V):
 return {frozenset((a,b)) for a,b in zip(V,V[1:])}
for r in range(4):
 C=[(0,r),(0,(r+2)%4),(1,(r+1)%4),(1,(r+3)%4)]
 W=[(0,1,(0,1)),(0,1,(1,0)),(2,3,(1,0)),(2,3,(0,1)),(0,2,(2,)),(1,3,(2,))]
 acts=[]
 for a,b,w in W:
  P,val=walk(w,*C[a]);assert P[-1]==C[b]
  acts.append((P,val))
 assert sorted(len(P)-1 for P,e in acts)==[1,1,2,2,2,2]
 inside=[z for A,e in acts for z in A[1:-1]]
 assert len(inside)==len(set(inside))==4 and not set(inside)&set(C)
 assert sum(len(arcs(A)) for A,e in acts)==len(set().union(*[arcs(A) for A,e in acts]))==10
 assert [e for A,e in acts]==[(-1,0),(1,0),(-1,0),(1,0),(0,1),(0,1)]
 P,q=walk(hexword,0,r)
 Q,z=walk(hexword,0,(r+2)%4)
 assert len(set(P[:-1]))==len(set(Q[:-1]))==6 and q==z==(0,0)
 assert P==acts[0][0]+[C[3]]+list(reversed(acts[2][0]))[1:]+[C[0]]
 assert Q==list(reversed(acts[1][0]))+[C[2]]+acts[3][0][1:]+[C[1]]
 assert arcs(P)&arcs(Q)==arcs(acts[4][0])|arcs(acts[5][0])
 for k in (1,3):
  V,z=walk((2,0,2,1) if k==1 else (2,1,2,0),0,r)
  assert V[-1]==V[0] and z==(-1,2)
P,q=walk((0,2,1,2),0,0);assert P[-1]==P[0] and len(set(P[:-1]))==4 and q==(1,-2)
print('PASS two opposite balanced hexes at each start, rank-one rail motifs, and residual wrap directions')

def fmt(U):return tuple(sorted((k,int(v)) for k,v in U.items() if v))
def sub(U,V):
 C=Counter(dict(U));C.subtract(dict(V));return fmt(C)
def shift(R,s):return tuple(((i,j+s),v) for (i,j),v in R)
def aug(R):
 C=Counter()
 for (i,j),v in R:C[i,0]+=v
 return fmt(C)
@lru_cache(maxsize=20000)
def hnf(rows):
 K=sorted({k for R in rows for k,v in R})
 if not K:return ()
 ds=[dict(R) for R in rows]
 M=DomainMatrix([[R.get(k,0) for R in ds] for k in K],(len(K),len(rows)),ZZ)
 return tuple(tuple((k,int(v)) for k,v in zip(K,R) if v)
              for R in hermite_normal_form(M).transpose().to_list())
def odd_hnf(rows):
 B=hnf(rows)
 while B:
  keys=sorted({k for R in B for k,v in R})
  N={a:i for i,a in enumerate(keys)}
  D={}
  for i,R in enumerate(B):
   x=sum(1<<N[k] for k,v in R if v%2);y=1<<i
   while x and x.bit_length() in D:
    z,j=D[x.bit_length()]; x^=z; y^=j
   if x:D[x.bit_length()]=x,y;continue
   C=Counter()
   for k,R in enumerate(B):
    if (y>>k)&1:C.update(dict(R))
   assert all(c%2==0 for c in C.values())
   N=hnf(B+(fmt({k:c//2 for k,c in C.items()}),))
   assert B!=N
   B=N;break
  else:return B
 return B
def rem(H,R):
 C=Counter(dict(R))
 for row in reversed(H):
  k,c=row[-1];h=C.get(k,0)//c
  if h:
   for j,v in row:C[j]-=h*v
 return fmt(C)
R=((0,1,2,0,None),(0,1,2,1,0),(2,3,2,0,2),(2,3,2,1,1),(0,2,1,0,None),(1,3,1,0,None))
def tape(r,w):
 assert all(0<=c<len(R) for c in w) and all(a!=b for a,b in zip(w,w[1:]+w[:1]))
 pts=[(r,0)]
 terms=[];weight=0
 for i,j in enumerate(w,1):
  x,y,l,n,v=R[j];u,z=pts[-1]
  weight+=l
  if u==x:
   pts.append((y,z+n))
   if v is not None:terms.append((i,v,z+n,1))
  else:
   assert u==y
   pts.append((x,z-n))
   if v is not None:terms.append((i,v,z,-1))
 assert pts[0][0]==pts[-1][0] and weight in (4,8,16,32)
 P=[]
 for i,(r,n) in enumerate(pts):
  C=Counter()
  for j,v,z,c in terms:
   if j<=i:C[v,n-z]+=c
  P.append((r,fmt(C)))
 collisions=set()
 for (u,A),(v,B) in combinations(P[:-1],2):
  if u==v:
   z=sub(A,B);assert z
   if z[0][1]<0:z=tuple((k,-v) for k,v in z)
   collisions.add(z)
 return weight,P[-1][1],sorted(collisions)
J=json.loads((D/'rail-chart.json').read_text())
seen={}
summary=Counter()
def rail_visit(i,H):
 if i in seen:
  assert seen[i]==H;return
 assert 0<=i<len(J)
 seen[i]=H; row=J[i]
 if row=='pair-equality':
  assert not rem(H,(((0,0),-1),((1,0),1),((2,0),1)))
  summary[row]+=1
  return
 if row=='fixed':
  AH=hnf(tuple(aug(R) for R in H))
  assert (not rem(AH,(((0,0),1),)) or not rem(AH,(((1,0),1),((2,0),-1))))
  summary[row]+=1
  return
 r,w,ch=row
 L,z,A=tape(r,w)
 assert not rem(H,z) and len(A)==len(ch) and all(rem(H,q) for q in A)
 summary[str(L)]+=1
 for q,k in zip(A,ch):
  z=rem(H,q)
  N=odd_hnf(H+tuple(shift(z,j) for j in range(-2,3)))
  assert H!=N
  rail_visit(k,N)
rail_visit(0,())
assert len(seen)==len(J)==415
assert summary=={'fixed':282,'pair-equality':38,'16':76,'32':12,'8':7}
print('PASS all 415 rank-one motif nodes',dict(sorted(summary.items())))

# Imported literal translation tapes, checked on direct residues rather than
# the source verifier's HNF representation of vertices.
def nxt(v,j):
 s,r=v
 return (1-s,(r+(1-2*s)*(0,2,1)[j])%4)
def edge(v,u):return tuple(sorted((v,u)))
tree=set()
queue=deque([(0,0)]);yes={(0,0)}
while queue:
 z=queue.popleft()
 for j in range(3):
  w=nxt(z,j)
  if w not in yes:yes.add(w);queue.append(w);tree.add(edge(z,w))
V=list(product(range(2),range(4)))
C=sorted({edge(v,nxt(v,c)) for v in V for c in range(3)}-tree)
assert len(yes)==8 and len(C)==5
raw=json.loads((D/'translation-chart.json').read_text())
def sparse(row):return tuple(((i,0),v) for i,v in enumerate(row) if v)
h={tuple(map(sparse,H)):(len(w),(s,2*x+y),w) for H,(_l,_k,(s,(x,y)),w,_c,_d) in raw}
seen=set()
def tr_visit(B):
 if B in seen:return
 seen.add(B);L,z,w=h[B]
 assert L in (4,8,16) and all(a!=b for a,b in zip(w,w[1:]+w[:1]))
 k=z;P=[(k,())];vals=Counter()
 for c in w:
  n=nxt(k,c);a=edge(k,n)
  if a in C: vals[C.index(a),0]+=1-2*k[0]
  k=n;P.append((k,fmt(vals)))
 assert k==z and not rem(B,P[-1][1])
 for (u,s),(v,t) in combinations(P[:-1],2):
  if u==v:
   R=rem(B,sub(s,t));assert R
   CC=hnf(B+(R,));assert CC!=B
   tr_visit(CC)
tr_visit(())
assert len(seen)==len(h)==11
print('PASS all 11 pure-translation cyclic cube nodes')
