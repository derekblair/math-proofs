from pathlib import Path
from itertools import combinations
import sys
ours=Path(sys.argv[1]);their=Path(sys.argv[2])
A={};B={}
for t in sorted(ours.glob('*.txt')):
    q=[int(x) for x in t.read_text().split()]
    assert len(q)==15
    A[tuple(q)]=t.stem
pairs=list(combinations(range(5),2))
edges=[(i,j) for i,j in combinations(range(10),2) if not set(pairs[i])&set(pairs[j])]
for u in sorted(their.glob('*.txt')):
    x=[int(z) for z in u.read_text().split()]
    assert x[0]==5 and len(x)==66
    q=tuple(x[41:51]);z=x[51:]
    masks=tuple(sum(1<<i for i,a in enumerate(z) if a==j) for j in range(5))
    B[q+masks]=u.stem
assert len(A)==len(B)==16 and set(A)==set(B)
print('PASS exact chart identity (q map and five Petersen colors):', sorted((x,B[k]) for k,x in A.items()))
