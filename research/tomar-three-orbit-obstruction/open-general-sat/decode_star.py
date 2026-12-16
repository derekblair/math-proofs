from collections import Counter
from itertools import combinations,product
from pathlib import Path
import json,sys
base=Path(sys.argv[1]); M=json.loads(base.with_suffix('.json').read_text())
L=Path(sys.argv[2]).read_text().splitlines()
assert 's SATISFIABLE' in L
S={int(t)for row in L if row.startswith('v ') for t in row[2:].split()if int(t)}
assert all(-t not in S for t in S)
assert all(any(int(i) in S for i in r.split()[:-1])for r in base.with_suffix('.cnf').read_text().splitlines()if r and r[0] not in 'cp')
def true(x):return x if isinstance(x,bool) else x in S
T=[tuple(x for x,v in enumerate(row)if true(v))for row in M['V']]
assert all(len(t)==3 for t in T)
P=set(range(27))
Z=[T[9*r:9*r+9]for r in range(13)]
A=[[[T[b]for b,row in enumerate(shore)if true(row[a])]for a in range(9)]for shore in M['A']]
M['omits']=M['O'];M['mixed']=False
def isPC(C):return len(C)==9 and Counter(v for t in C for v in t)==Counter(P)
assert all(isPC(x)for x in Z+sum(A,[]))
own={t:r for r,cv in enumerate(Z)for t in cv}
assert Counter(p for t in own for p in combinations(t,2))==Counter(combinations(range(27),2))
assert all(Counter(t for cv in R for t in cv)==Counter(t for t,r in own.items()if r not in om)for R,om in zip(A,M['omits']))
assert all(sorted(own[t] for t in cv)==sorted(set(range(13))-set(om))for R,om in zip(A,M['omits'])for cv in R)
assert all(len(set(C)&set(D))<=1 for R,U in combinations(A,2) for C,D in product(R,U))
N=[(0,0,1),(0,1,0),(0,1,1)]
V={v for v in product(range(3),repeat=3)if next((c for c in v if c),0)==1}
sigs={tuple(i in L for L in M['omits'])for i in range(13)}
def signature(v):return tuple(sum(c*d for c,d in zip(v,n))%3==0 for n in N)
vx={}
assert sigs=={signature(v)for v in V}
for s in sigs:
 W=sorted(v for v in V if signature(v)==s)
 I=[i for i in range(13)if s==tuple(i in L for L in M['omits'])]
 assert len(W)==len(I)
 vx.update(zip(I,W))
assert all(sum(sum(c*d for c,d in zip(v,n))%3==0 for n in N) in (0,1,3)for v in V)
cs=[]
for om in M['omits']:
 G=[set()for _ in range(27)]
 for r in om:
  for t in Z[r]:
   for u,v in combinations(t,2):G[u].add(v);G[v].add(u)
 assert all(len(G[v])==8 for v in P)
 remain=set(P);q=[]
 while remain:
  T={min(remain)};Q=list(T)
  for v in Q:
   for u in G[v]-T:T.add(u);Q.append(u)
  remain-=T;q.append(len(T))
 cs.append(sorted(q))
if M['graph']=='connected':assert cs==[[27]]*3
if M['graph']=='nonsplit':assert all(c!=[9,9,9]for c in cs)
ys=[sum(len({p//9 for p in b})==1 for b in cv)for cv in Z]
if M['mixed']:assert any(0<c<9 for c in ys)
print('verified STS and three compatible resolutions; connectivity',cs,'internal block profile',ys)
D=dict(parallel=Z,orthogonal=A,labels=[vx[r]for r in range(13)],lines=N,componentOrders=cs)
base.with_suffix('.witness.json').write_text(json.dumps(D,separators=(',',':')))
