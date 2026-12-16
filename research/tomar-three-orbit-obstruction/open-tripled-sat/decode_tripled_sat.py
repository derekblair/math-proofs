"""Independent semantic validator (also checks the complete SAT assignment against DIMACS)."""
from itertools import combinations, product
from pathlib import Path
from collections import Counter
import json,sys
from plane_gap import gap
stem=Path(sys.argv[1]); cfg=json.loads(stem.with_suffix('.json').read_text())
fn=Path(sys.argv[2]); out=fn.read_text().splitlines()
assert 's SATISFIABLE' in out
m=set(int(n)for r in out if r.startswith('v ')for n in r[2:].split()if int(n))
cnf=stem.with_suffix('.cnf')
assert all(any(int(u) in m for u in r.split()[:-1])for r in cnf.read_text().splitlines()if r and r[0] not in 'cp')
def true(k):return k if isinstance(k,bool) else k in m
take=lambda row:next(i for i,k in enumerate(row)if true(k))
Z=[take(a)for a in cfg['Z']];D=[take(a)for a in cfg['D']]
P=cfg['P']; cross=[(i//9,i%9+9,Z[i]+18)for i in range(81)]
base=[[(x+f*9,y+f*9,z+f*9)for f,(x,y,z) in product(range(3),Q)]for Q in P]
base += [[cross[i]for i in range(81)if D[i]==d]for d in range(9)]
Q=[]
for l in range(3):
 R=[]
 for a in range(9):
  s=[cross[i]for i,row in enumerate(cfg['A'][l])if true(row[a])]
  for f,S in enumerate(cfg['B'][l][a]):
   t=take(S);s.append(tuple(9*f+p for p in P[t//3][t%3]))
  R.append(s)
 Q.append(R)
roles=[{cfg['internal'][l],*(4+d for d in cfg['exclusions'][l])}for l in range(3)]
norm=[(0,0,1),(0,1,0),(0,1,1)]
pts=[p for p in product(range(3),repeat=3)if next((x for x in p if x),0)==1]
v=[]
def axis(c,k):return sum(a*b for a,b in zip(c,k))%3==0
for char in product([False,True],repeat=3):
 U=[j for j in range(13)if tuple(j in L for L in roles)==char]
 V=[p for p in pts if tuple(axis(p,k)for k in norm)==char]
 assert len(U)==len(V)
 v.extend(zip(U,V))
L=[p for i,p in sorted(v)]
B=sum(base,[])
assert len(B)==117 and len(set(B))==117
assert Counter(t for b in B for t in combinations(b,2))==Counter(combinations(range(27),2))
for A in base+sum(Q,[]):assert sorted(p for b in A for p in b)==list(range(27))
which={b:i for i,A in enumerate(base)for b in A}
for H,E in zip(Q,roles):
 assert Counter(b for r in H for b in r)==Counter(b for b,l in which.items()if l not in E)
 assert all(sorted(which[b]for b in r)==sorted(set(range(13))-E)for r in H)
for A,B in combinations(Q,2):assert all(len(set(u)&set(v))<=1 for u,v in product(A,B))
comps=[]
for R in roles:
 g=[set()for _ in range(27)]
 for r in R:
  for t in base[r]:
   for x,y in combinations(t,2):g[x].add(y);g[y].add(x)
 W=set(range(27));cs=[]
 while W:
  S={min(W)};C=list(S)
  for x in C:
   for y in g[x]-S:S.add(y);C.append(y)
  W-=S;cs.append(len(S))
 comps.append(sorted(cs))
print('PASS literal KTS, all three resolutions compatible; component orders',comps)
print('plane gap:',gap(Q))
W=dict(parallel=base,labels=L,lines=norm,orthogonal=Q,components=comps)
Path(stem.stem+'-SAT-WITNESS.json').write_text(json.dumps(W,separators=(',',':')))
