"""Explore F_3 angular rank two Petersen quotients, modulo base automorphisms."""
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
import json
edge=lambda i,j:tuple(sorted((i,j)))
E=sorted({edge(i,(i+1)%5)for i in range(5)}|{edge(i+5,(i+2)%5+5)for i in range(5)}|{(i,i+5)for i in range(5)})
T=((0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,8),(4,9))
C=[e for e in E if e not in T]
P=list(combinations(range(5),2))
def mapping(f):
 if len(f)==10:return tuple(f)
 i=len(f)
 for k in P:
  if k not in f and all(((j,i) in E)==(not(set(f[j])&set(k))) for j in range(i)):
   w=mapping([*f,k])
   if w:return w
M=mapping([])
auts=[tuple(M.index(edge(p[a],p[b]))for a,b in M)for p in permutations(range(5))]
assert len(set(auts))==120 and all({edge(p[a],p[b]) for a,b in E}==set(E) for p in auts)
def transform(p):
 K={}
 for i,(a,b) in enumerate(C):
  v=tuple(int(k==i)for k in range(6))
  K[p[a],p[b]]=v
  K[p[b],p[a]]=tuple(-a for a in v)
 Z=(0,)*6
 A=[[]for _ in range(10)]
 for a,b in T:
  A[a].append(b);A[b].append(a)
 V={0:Z};Q=[0]
 for a in Q:
  for b in A[a]:
   if b in V:continue
   V[b]=tuple(x+y for x,y in zip(V[a],K.get((a,b),Z)));Q.append(b)
 return [tuple((x+y-z)%3 for x,y,z in zip(V[a],K.get((a,b),Z),V[b]))for a,b in C]
X=[transform(p)for p in auts]
def canon(T):
 A=next((v for v in T if any(v)),(0,0))
 det=lambda a,b:(a[0]*b[1]-a[1]*b[0])%3
 B=next((v for v in T if det(A,v)),None)
 if B is None:return None
 d=det(A,B)
 return tuple((det(v,B)*d%3,det(A,v)*d%3)for v in T)
P0=set()
for a,b in combinations(range(6),2):
 J=[i for i in range(a+1,6)if i!=b]
 for v in product(range(3),repeat=len(J)+sum(i>b for i in J)):
  R=[(0,0)]*6;R[a]=(1,0);R[b]=(0,1);it=iter(v)
  for i in J:R[i]=(next(it),next(it) if i>b else 0)
  assert canon(R)==tuple(R)
  P0.add(tuple(R))
assert len(P0)==(3**6-1)*(3**6-3)//((9-1)*(9-3))
exterior_planes=len(P0)
tally={}
K4=list(combinations(range(4),2))
KL=[(0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5),(0,3),(2,5)]
def certificate(row):
 a=row['C']
 W={e:(0,0) for e in T}
 W.update({e:divmod(i,3) for e,i in zip(C,a)})
 W.update({(b,a):(-x,-y) for (a,b),(x,y) in list(W.items())})
 mode=row['mode']; L=row['ell']; curr=row['paths']
 assert mode in ('L','K4') and L>0 and L&(L-1)==0
 S=K4 if mode=='K4' else KL
 assert len(curr)==len(S)
 seq=range(6) if mode=='K4' else [0,1,4,2,3,5,6,7,8]
 B={0:(curr[0][0],0,0)}
 used=set(B.values())
 for i in seq:
  u,v=S[i]; A=curr[i]
  if u not in B:u,v=v,u;A=A[::-1]
  z,x,y=B[u]; assert A[0]==z and len(A)==1+L*(3 if mode=='L' and i>=7 else 1)
  for j,b in enumerate(A[1:]):
   h,k=W[z,b]
   z,x,y=b,(x+h)%3,(y+k)%3
   w=(z,x,y)
   if j+2<len(A):
    assert w not in used
    used.add(w)
  if v in B:assert B[v]==w
  else:
   assert w not in used
   B[v]=w
   used.add(w)
 assert len(used)==(6*L-2 if mode=='K4' else 13*L-3)
 tally[mode,L]=tally.get((mode,L),0)+1

f=Path(__file__).with_name('certificates.jsonl')
rows=[json.loads(l)for l in f.read_text().splitlines()]
assert len(rows)==150
for i,row in enumerate(rows):
 R=min(P0)
 orb={canon(tuple(tuple(sum(z*R[i][j] for i,z in enumerate(l))%3 for j in range(2))for l in L))for L in X}
 assert orb<=P0
 P0-=orb
 assert row['i']==i and row['C']==[3*a+b for a,b in R] and row['orbit']==len(orb)
 certificate(row)
assert not P0
print(exterior_planes,'planes in',len(rows),'orbits, exact charts', sorted(tally.items()))
