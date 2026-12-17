"""Ordered role and held-auxiliary columns of the 371 order-nine TD(5,9) species."""
from pathlib import Path
from itertools import combinations,permutations
A=list(Path('catalogue-oa.txt').read_text().splitlines());n=int(A.pop(0));assert n==371 and len(A)==81*n
Z=Path('inputs');Z.mkdir(exist_ok=True)
D={};i0=0
for i in range(n):
 V=[tuple(map(int,x.split()))for x in A[81*i:81*(i+1)]]
 assert all(len({(v[a],v[b])for v in V})==81 for a,b in combinations(range(5),2))
 for d,e in permutations(range(5),2):
  W=tuple(t[1:]for t in sorted((v[e],v[d],*(v[j]for j in range(5)if j not in (d,e)))for v in V))
  name=f'{i:03d}-{d}-{e}.TD'
  if W in D:continue
  D[W]=name
  (Z/name).write_text(''.join(' '.join(map(str,q))+'\n'for q in W))
print('ordered checks',n*20,'literal-deduplicated',len(D))
