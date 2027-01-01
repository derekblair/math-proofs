from pathlib import Path
from collections import Counter
from itertools import product,permutations,combinations
import json,sys
for fn in sys.argv[1:]:
 seed=json.loads(next(x.removeprefix('SEED ') for x in Path(fn).read_text().splitlines() if x.startswith('SEED ')))
 A,H,L,M=map(seed.__getitem__,('A','H','L','M'))
 assert len(A)==4
 edge=lambda i,j:(A[i]>>j)&1
 edg=lambda W,i,j:(W[i]>>j)&1
 subsets=[m for m in range(16) if not any(all(m>>i&1 for i in T) and all(edge(i,j) for i,j in combinations(T,2)) for T in combinations(range(4),3))]
 pat=[]
 for v,C in enumerate(seed['type']):
  E=[q for q in range(4) if edge(v,q)]; qv=set()
  for W in C:
   D=[w.bit_count() for w in W]
   for J in permutations(range(len(W)),len(E)):
    if any(D[t]!=(4 if H[v]>>i&1 else 2 if L[v]>>i&1 else 3) for t,i in zip(J,E)):continue
    if any(edg(W,J[i],J[j])!=edge(E[i],E[j]) for i,j in combinations(range(len(E)),2)):continue
    if any(D[i]!=3 for i in range(len(W)) if i not in J):continue
    norm=tuple(sorted(Counter(sum(1<<q for q,t in zip(E,J) if edg(W,i,t)) for i in range(len(W)) if i not in J).items()))
    qv.add(norm)
  pat.append(qv)
 eqsets=[]
 for v in range(4):
  opts=[]
  for C in pat[v]:
   B=dict(C)
   opts.append([(tuple(t for t,m in enumerate(subsets) if m>>v&1 and (m&A[v])==k),B.get(k,0))
                 for k in range(16) if k&A[v]==k])
  eqsets.append(opts)
 sols=set()
 for combo in product(*eqsets):
  data=((tuple(range(len(subsets))),24),)+tuple(t for row in combo for t in row)
  E=[(set(T),s) for T,s in data]
  order=sorted(range(len(subsets)),key=lambda j:-sum(j in T for T,s in E))
  pos=[[i for i,(T,s) in enumerate(E) if j in T] for j in order]
  left=[s for T,s in E];X=[0]*len(subsets)
  def rec(i):
   if i==len(order):
    assert all(x==0 for x in left);sols.add(tuple(X));return
   j=order[i]; low=0;high=24
   for p in pos[i]:
    high=min(high,left[p])
    if not any(l in E[p][0] for l in order[i+1:]):low=max(low,left[p])
   if low>high:return
   for z in range(low,high+1):
    X[j]=z
    for p in pos[i]:left[p]-=z
    rec(i+1)
    for p in pos[i]:left[p]+=z
  rec(0)
 Path(fn+".mem.json").write_text(json.dumps([[m for m,n in zip(subsets,s) for _ in range(n)] for s in sorted(sols)]))
 print(fn,'marked chart signatures',tuple(map(len,pat)),'ordinary membership distributions',len(sols))
 if len(sols)<10:
  print(*[{f'{m:04b}':n for m,n in zip(subsets,s) if n} for s in sorted(sols)],sep='\n')
