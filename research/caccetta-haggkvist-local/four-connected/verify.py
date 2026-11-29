"""Stdlib-only verification, no call to the floating-point solver."""
from fractions import Fraction as Q
from itertools import combinations,product
from pathlib import Path
from math import gcd
from collections import Counter
import json

T=sorted(t for t in product((-1,0,1),repeat=3) if -1 in t and 1 in t)
def match(t,u):
 paths={ (a,b) for a,b in zip(t,u) if a*b==-1 }
 return paths=={(-1,1),(1,-1)}
def sets(L):
 for k in range(1,len(L)+1):yield from combinations(L,k)
def case_sets():
 assert not any(all(match(t,u) for t,u in combinations(four,2))for four in combinations(T,4))
 out=set()
 for a in sets(T):
  common=[v for v in T if all(match(u,v)for u in a)]
  for b in sets(common):
   out.add(tuple(sorted((a,b))))
   for c in sets([v for v in common if all(match(u,v)for u in b)]):
    out.add(tuple(sorted((a,b,c))))
 return out
def graph_rows(blocks,sgn):
 coords=tuple(range(3))
 A=set()
 for (i,j),v in zip(combinations(coords,2),sgn):
  if v==1:A.add((i,j))
  if v==-1:A.add((j,i))
 S=[]
 for p,part in enumerate(blocks):
  for t in part:S.append((p,t))
 assert all(len(t)==3 for _,t in S)
 for k,(_,t) in enumerate(S,3):
  for i,v in enumerate(t):
   if v==1:A.add((k,i))
   if v==-1:A.add((i,k))
 # Every prescribed arc and all forbidden triangles use at most one block type.
 fixed=lambda u,v:u<3 or v<3
 v0=tuple(range(3+len(S)))
 for u,v in A:
  for w in v0:
   if (v,w) in A and (w,u) in A:return None
 for u,v in combinations(coords,2):
  if (u,v) in A or (v,u) in A:continue
  if not any((u,w)in A and (w,v)in A for w in v0):return None
  if not any((v,w)in A and (w,u)in A for w in v0):return None
 for u,v in product(v0[3:],repeat=2):
  if u!=v and S[u-3][0]==S[v-3][0]:
   if not any((w,u)in A and(v,w)in A for w in coords):
    A.add((u,v)) # upper envelope; arcs within one block are not asserted
 return [[1 if u==v else (3 if (u,v)in A else 0)for v in v0]for u in v0]
def clauses(rows):
 n=len(rows)
 for k in range(2,n):
  for T in combinations(range(n),k):
   yield tuple(sorted({tuple(1 if j in T else rows[i][j]for j in range(n))for i in T})),T

def check():
 expected=set()
 for b in case_sets():
  for s in product((-1,0,1),repeat=3):
   R=graph_rows(b,s)
   if R is not None:expected.add((b,s))
 out=set(); hist=Counter()
 data=json.loads(Path('certs.json').read_text())
 exact_leaves=set()
 for b,s,tree in data:
  b=tuple(tuple(tuple(t)for t in g)for g in b);s=tuple(s);key=(tuple(sorted(b)),s)
  assert key in expected and key not in out;out.add(key)
  R=graph_rows(b,s); C=list(clauses(R)); n=len(R)
  def visit(R,tree):
   typ,*rest=tree
   hist[typ]+=1
   if typ=='dual':
    w,=rest; ws=[Q(x)for x in w]
    assert len(ws)==len(R)
    assert all(x>=0 for x in ws) and sum(ws)>=1
    assert all(sum(ws[i]*R[i][j]for i in range(len(R)))<=1 for j in range(n))
    d=1
    for z in ws:d=d*z.denominator//gcd(d,z.denominator)
    exact_leaves.add((tuple(tuple(r)for r in R),tuple(int(z*d)for z in ws),d))
   else:
    assert typ=='branch'
    i,children=rest
    rows,sub=C[i];assert len(children)==len(rows)
    for child,row in zip(children,rows):visit(R+[row],child)
  visit(R,tree)
 assert out==expected
 print(f'exact verifier: {len(out)} templates, {hist["branch"]} branch nodes, {hist["dual"]} exact dual leaves, {len(exact_leaves)} distinct matrix leaves')
 return exact_leaves
if __name__=='__main__':check()
