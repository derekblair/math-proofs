"""Necessary marked-Q1 corner needs N2, unless a T2 or N8/N9 was retained."""
from itertools import combinations_with_replacement
from geom import target
# Only core no T2 and N8/N9, not any fine marked palette.
S=[(d,m) for d in range(4,10) for m in range(d+1)
   if not target(d,m) and (d,m) not in {(9,8),(9,9)}]
Q=(4,1); N2=(9,2)
H=[(d,m) for d,m in S if 1<=m<d and not target(d+2,m)]
assert H==[(5,4),(6,3),(7,2),(7,3),(8,1),(8,2),(9,1),(9,2)]
print('Q1 marked-edge holders',H,flush=True)
R=[]
for (d,m),(e,n) in combinations_with_replacement([x for x in H if x!=N2],2):
 for t in range(1,min(2,m,n)+1):
  if not 2-t<=min(d-m,e-n) or target(d+e-2,m+n-t):continue
  z=(d+e-2,m+n-1-t)
  R.append(((d,m),(e,n),t,z))
  assert target(*z)
assert len(R)==6
print('No-N2 compatible actual marked corner rows:',R,flush=True)
