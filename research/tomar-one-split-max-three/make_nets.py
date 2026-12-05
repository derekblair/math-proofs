"""Independent list of all labelled order-nine nine-triple complements."""
from itertools import combinations
from collections import defaultdict
def mask(A):return sum(1<<x for x in A)
I={p:i for i,p in enumerate(combinations(range(9),2))}
Q=[(mask(I[e]for e in combinations(t,2)),mask(t))for t in combinations(range(9),3)]
Z=defaultdict(list)
for e,p in Q:
 for j in range(36):
  if e>>j&1:Z[j].append((e,p))
def dfs(U):
 if not U:
  yield ();return
 p=(U&-U).bit_length()-1
 for a,b in Z[p]:
  if a&U==a:
   for J in dfs(U^a):yield (b,*J)
C=sorted({tuple(sorted(q))for q in dfs((1<<36)-1)})
assert len(C)==840
seen=set()
with open('netslookup.txt','w')as f:
 for R in C:
  p=sorted(c for c in combinations(R,3)if c[0]|c[1]|c[2]==511 and sum(c)==511)
  assert len(p)==4 and len(set(sum(p,())))==12
  for j,a in enumerate(p):
   z=tuple(sorted(set(R)-set(a)))
   assert len(z)==9 and z not in seen
   seen.add(z)
   print(*z,*sum(p,()),j,file=f)
assert len(seen)==3360
