"""Unknown STS, unknown base resolution, three concurrent Tomar resolutions."""
from itertools import combinations,product
from pathlib import Path
import argparse,json
import cnf_common as cnf
from cnf_common import add,atmost,conj,disj,exact,fresh,neg
k=argparse.ArgumentParser();k.add_argument('graph',choices=['any','nonsplit','connected']);k.add_argument('out');k.add_argument('--fix');k.add_argument('--plane-gap',action='store_true');p=k.parse_args()
Q=range(27);R=range(13);X=range(9);L=range(3);B=range(117)
O=[{0,1,2,3},{0,4,5,6},{0,7,8,9}]
F=[sorted(set(R)-g)for g in O]
J=[{r:a for a,r in enumerate(s)}for s in F]
V=[]
for r in R:
 known={0,2*r+1,2*r+2}
 for j in X:V.append([x in known if j==0 else False if x in known else fresh() for x in Q])
for r,x in product(R,Q):exact(V[9*r+j][x]for j in X)
# At most 3 per unknown slot. The point partition of a role into nine such
# slots makes each exactly 3 (including the already fixed star slot).
def atmost3(L):
 old=[True,False,False,False]
 for x in L:
  if x is False:continue
  add(neg(x),neg(old[3]))
  new=[True,fresh(),fresh(),fresh()]
  for i in range(1,4):
   add(neg(old[i]),new[i])
   add(neg(old[i-1]),neg(x),new[i])
  old=new
for r in R:
 for j in range(1,9):atmost3(V[9*r+j])
 # Sort the other eight (mutually disjoint) slots by their least point.
 for j in range(1,8):
  U,W=V[9*r+j],V[9*r+j+1]
  below=[]
  for x in Q:
   add(neg(W[x]),*below)
   if U[x] is not False:below.append(U[x])
hit={}
for x,y in combinations(range(1,27),2):
 a=[conj(V[b][x],V[b][y])for b in B];exact(a)
 hit[x,y]=a
A=[]
for l in L:
 H=[]
 for b in B:
  r,j=divmod(b,9)
  H.append([False for a in X] if r in O[l] else [a==J[l][r]for a in X] if j==0 else [fresh()for a in X])
 A.append(H)
 for r in F[l]:
  for j in X:exact(H[9*r+j])
  for a in X:exact(H[9*r+j][a]for j in X)
 for a,x in product(X,Q):
  exact(conj(H[b][a],V[b][x])for b in B if (b//9) not in O[l])
G={}
for l,m in combinations(L,2):
 for a,c in product(X,repeat=2):
  H=[conj(A[l][b][a],A[m][b][c])for b in B if b//9 not in O[l]|O[m]]
  atmost(H)
  if p.plane_gap:G[l,m,a,c]=neg(disj(H))
if p.plane_gap:
 tri={t:fresh()for t in product(X,repeat=3)}
 for (l,m,a,b),g in G.items():
  ts=[u for t,u in tri.items()if t[l]==a and t[m]==b]
  add(neg(g),*ts);atmost(ts)
  for u in ts:add(-u,g)
if p.graph!='any':
 for l in L:
  E={}
  for x,y in combinations(Q,2):
   if x==0:E[x,y]=E[y,x]=((y-1)//2) in O[l]
   else:E[x,y]=E[y,x]=disj(hit[x,y][b]for b in B if b//9 in O[l])
  if p.graph=='nonsplit':
   add(*(conj(conj(E[x,y],E[x,z]),neg(E[y,z]))for x in Q for y,z in combinations([i for i in Q if i!=x],2)))
  else:
   H=[i==0 for i in Q]
   for j in range(8):H=[disj([H[x],*(conj(E[x,y],H[y])for y in Q if x!=y)])for x in Q]
   for h in H:add(h)
if p.fix:
 W=json.loads(Path(p.fix).read_text())
 rows=W['parallel']; res=W['orthogonal']
 def dot(a,b):return sum(u*v for u,v in zip(a,b))%3
 omitted=[{i for i,a in enumerate(W['labels'])if dot(a,n)==0}for n in W['lines']]
 centre,=set.intersection(*omitted)
 new=[centre,*[i for s in omitted for i in sorted(s-{centre})],*sorted(set(R)-set.union(*omitted))]
 assert len(new)==len(set(new))==13
 mp={0:0}
 for r,t in enumerate(new):
  old=next(b for b in rows[t]if 0 in b)
  a,b=sorted(set(old)-{0});mp[a]=2*r+1;mp[b]=2*r+2
 assert set(mp.values())==set(Q)
 inverse={}; indexed=[]
 for r,t in enumerate(new):
  row=sorted(tuple(sorted(mp[x]for x in b))for b in rows[t])
  for j,b in enumerate(row):
   z=9*r+j;inverse[b]=z;indexed.append(b)
   for x in b:add(V[z][x])
 for l in L:
  for q in res[l]:
   rr=[tuple(sorted(mp[x]for x in b))for b in q]
   h=next(inverse[b]//9 for b in rr if 0 in b)
   a=J[l][h]
   for b in rr:add(A[l][inverse[b]][a])
out=Path(p.out)
out.with_suffix('.json').write_text(json.dumps(dict(V=V,A=A,O=list(map(sorted,O)),graph=p.graph),separators=(',',':')))
with out.with_suffix('.cnf').open('w') as o:
 print('p cnf',cnf.n,len(cnf.S),file=o)
 for clause in cnf.S:print(*clause,0,file=o)
print('vars',cnf.n,'clauses',len(cnf.S))
