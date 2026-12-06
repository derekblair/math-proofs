from itertools import combinations
from pathlib import Path
from collections import Counter
import json
E=list(combinations(range(8),2))
S=[3,5,6,9,10,12]
atom=lambda s,q:24+2*S.index(s)+q
small=lambda p,k:8+4*p+k
deep=lambda missing:36+missing
edges=lambda mask:[e for i,e in enumerate(E) if mask>>i&1]
points=[0]*8+[1<<p for p in range(4) for _ in range(4)]+[s for s in S for _ in range(2)]+[15^(1<<p) for p in range(4)]
seeds=[json.loads(z) for z in Path('SEEDS.jsonl').read_text().splitlines()]
samples=[json.loads(z) for z in Path('SAMPLE.jsonl').read_text().splitlines()]
assert len(seeds)==len(samples)==16
codes=Counter()
for seed,res in zip(seeds,samples):
 status=res['status'];codes[status]+=1
 if status!='exterior':
  assert status=='budget' and not res.get('lines')
  continue
 lines=[]
 for p,F in enumerate(seed['complementMatchingMasks']):
  for i,(z,w) in enumerate(edges(F)):
   lines.append((z,w,small(p,i),deep(p)))
 for j,s in enumerate([3,5,9]):
  C=seed['rectangleCodes'][j]
  for k in range(4):
   z,w=E[(C>>(5*k))&31]
   lines.append((z,w,atom(s,k//2),atom(15^s,k%2)))
 for s in res['lines']:
  if s['kind']=='0112':
   z,q,u,v=s['points']
   lines.append((z,atom(q//2,q%2),8+u,8+v))
  elif s['kind']=='1111':
   lines.append(tuple(8+u for u in s['points']))
  else:raise AssertionError(s)
 assert len(lines)==84
 for s in S:
  lines.append((atom(s,0),atom(s,1),*(deep(q) for q in range(4) if not s>>q&1)))
 for p in range(4):
  Q=[q for q in range(4) if q!=p]
  local=[(i//2,i%2,(i//2)^(i%2)) for i in range(4)]
  for i,r in enumerate(local):
   lines.append((small(p,i),*(atom((1<<p)|(1<<q),r[j]) for j,q in enumerate(Q))))
  for j,q in enumerate(Q):
   s=(1<<p)|(1<<q)
   for b in (0,1):
    two=[small(p,i) for i,r in enumerate(local) if r[j]!=b]
    lines.append((atom(s,b),deep(q),*two))
 pair=Counter()
 for line in lines:
  assert len(set(line))==4
  for a,b in combinations(sorted(line),2):
   pair[a,b]+=1
 assert len(lines)==130 and pair==Counter(combinations(range(40),2))
 for p in range(4):
  v={i for i,m in enumerate(points) if m>>p&1}
  inside=[L for L in lines if set(L)<=v]
  assert len(v)==13 and len(inside)==13
  assert Counter((a,b) for L in inside for a,b in combinations(sorted(L),2))==Counter(combinations(sorted(v),2))
print(f"{codes['exterior']} independently reconstructed 40-point pair designs with four specified 13-point planes; {codes['budget']} sample searches unresolved at the node limit.")
