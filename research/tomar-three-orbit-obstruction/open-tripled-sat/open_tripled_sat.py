"""No cross TD fixed: two complete concurrency patterns for the pure-class tripled KTS family."""
from itertools import product,combinations
from pathlib import Path
import argparse,json
arg=argparse.ArgumentParser()
arg.add_argument('order',choices=['internal','cross'])
arg.add_argument('graph',choices=['any','nonsplit','connected'])
arg.add_argument('out'); arg.add_argument('--fix'); arg.add_argument('--plane-gap',action='store_true'); arg.add_argument('--fix-only-aux',type=float); a=arg.parse_args()
cla=[]; count=0
def fresh():
 global count
 count+=1;return count
def add(*L):
 if any(x is True for x in L):return
 S={x for x in L if x is not False}
 if any(-l in S for l in S):return
 cla.append(tuple(sorted(S)))
def conjunction(x,y):
 if x is True:return y
 if y is True:return x
 if x is False or y is False:return False
 if x==y:return x
 if x==-y:return False
 z=fresh();add(-z,x);add(-z,y);add(-x,-y,z);return z
def disjunction(X):
 X=list(X)
 if any(x is True for x in X):return True
 X=[x for x in X if x is not False]
 if not X:return False
 if len(X)==1:return X[0]
 z=fresh();add(-z,*X)
 for x in X:add(-x,z)
 return z
def atmost(L):
 L=list(L)
 if any(x is True for x in L):
  assert sum(x is True for x in L)==1
  for x in L:
   if x is not True and x is not False:add(-x)
  return
 L=[x for x in L if x is not False]
 if len(L)<6:
  for p,q in combinations(L,2):add(-p,-q)
 else:
  m=fresh();add(-L[0],m)
  for t in L[1:-1]:
   n=fresh();add(-t,n);add(-m,n);add(-t,-m);m=n
  add(-L[-1],-m)
def one(L):
 L=list(L);add(*L);atmost(L)

V=list(product(range(3),repeat=2)); IN=[(1,0),(0,1),(1,1),(1,2)]
P=[[tuple(i for i,p in enumerate(V)if (p[0]*u+p[1]*v)%3==b)for b in range(3)]for u,v in IN]
R=[tuple(list(range(9*i,9*i+9)))for i in range(9)]
XY=list(product(range(9),repeat=2)); K=list(range(81)); F=list(range(3)); J=list(range(9))
Z=[[fresh()for _ in J]for _ in K]; D=[[fresh()for _ in J]for _ in K]
for C in (Z,D):
 for row in C:one(row)
 for f in (0,1):
  for x,z in product(J,repeat=2):one(C[i][z]for i,t in enumerate(XY)if t[f]==x)
for d,z in product(J,repeat=2):one(conjunction(Z[i][z],D[i][d])for i in K)
add(Z[0][0]);add(D[0][0])

il=[0,0,0] if a.order=='internal' else [0,1,2]
om=([0,1,2],[3,4,5],[6,7,8]) if a.order=='internal' else ([0,1,2],[0,3,4],[0,5,6])
allowed=[[d for d in J if d not in om[l]]for l in F]
B=[[[[None for j in range(12)]for f in F]for c in J]for l in F]
A=[[[fresh()for c in J]for i in K]for l in F]
def intRole(t):return t//3
def triple(t):return P[t//3][t%3]
allowed_t=[[t for t in range(12) if t//3!=il[l]]for l in F]
for l in F:
 for i in K:
  for d in allowed[l]:add(-D[i][d],*A[l][i])
  atmost(A[l][i])
  for d in om[l]:
   for z in A[l][i]:add(-D[i][d],-z)
 for d,c in product(allowed[l],J):one(conjunction(A[l][i][c],D[i][d])for i in K)
 for c in J:
  for t in range(12):B[l][c][0][t]=(t==allowed_t[l][c])
  for f in (1,2):
   for t in range(12):B[l][c][f][t]=fresh() if t in allowed_t[l] else False
   one(B[l][c][f])
  for u in range(4):
   if u!=il[l]:one(B[l][c][f][t] for f in F for t in range(3*u,3*u+3))
  for f,p in product(F,J):
   use=[B[l][c][f][t]for t in allowed_t[l]if p in triple(t)]
   if f!=2:use.extend(A[l][i][c]for i,K in enumerate(XY)if K[f]==p)
   else:use.extend(conjunction(A[l][i][c],Z[i][p])for i in K)
   one(use)
 for f,t in product((1,2),allowed_t[l]):one(B[l][c][f][t] for c in J)

GAP={}
def negate(b):return not b if isinstance(b,bool) else -b
for l,m in combinations(F,2):
 for u,v in product(J,repeat=2):
  Y=[conjunction(A[l][i][u],A[m][i][v])for i in K]
  Y.extend(conjunction(B[l][u][f][t],B[m][v][f][t]) for f in F for t in range(12))
  atmost(Y)
  if a.plane_gap:GAP[l,m,u,v]=negate(disjunction(Y))
if a.plane_gap:
  W={p:fresh()for p in product(J,repeat=3)}
  for (l,m,u,v),z in GAP.items():
   T=[w for p,w in W.items()if p[l]==u and p[m]==v]
   atmost(T)
   add(negate(z),*T)
   for w in T:add(-w,z)

if a.graph!='any':
 for l in F:
  qidx={p:b for b,t in enumerate(P[il[l]])for p in t}
  R=[[[]for _ in range(3)]for _ in range(3)]
  S=[[[]for _ in range(3)]for _ in range(3)]
  for i,(x,y) in enumerate(XY):
   o=disjunction(D[i][d]for d in om[l]);R[qidx[x]][qidx[y]].append(o)
   for z in J:S[qidx[x]][qidx[z]].append(conjunction(o,Z[i][z]))
  R=[[disjunction(a)for a in row]for row in R]
  S=[[disjunction(a)for a in row]for row in S]
  if a.graph=='nonsplit':
   add(*(conjunction(a,b)for t in (R,S)for row in t for a,b in combinations(row,2)))
  else:
   for bits in range(1,511,2):
    out=[]
    for i,j in product(range(3),repeat=2):
     if (bits>>i&1)!=(bits>>(j+3)&1):out.append(R[i][j])
     if (bits>>i&1)!=(bits>>(j+6)&1):out.append(S[i][j])
    add(*out)
if a.fix:
 H=json.loads(Path(a.fix).read_text())
 if a.fix_only_aux is None:
  for i,(z,d)in enumerate(zip(H['Z'],H['D'],strict=True)):add(Z[i][z]);add(D[i][d])
 if 'A' in H:
  for l,rr in enumerate(H['A']):
   for i,c in enumerate(rr):
    if c is not None and (a.fix_only_aux is None or ((13*i+31*l)%97)/97<a.fix_only_aux):add(A[l][i][c])
  for l,rr in enumerate(H['B']):
   for c,R0 in enumerate(rr):
    for f,t in enumerate(R0):add(B[l][c][f][t])
out=Path(a.out)
with out.with_suffix('.cnf').open('w')as f:
 print('p cnf',count,len(cla),file=f)
 for C in cla:print(*C,0,file=f)
out.with_suffix('.json').write_text(json.dumps(dict(Z=Z,D=D,internal=il,exclusions=om,points=V,B=B,A=A,P=P),separators=(',',':')))
print('vars',count,'clauses',len(cla),file=__import__('sys').stderr)
