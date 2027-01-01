from collections import Counter, defaultdict
from itertools import combinations,permutations
from pathlib import Path
import json,sys
A8=json.loads(Path(sys.argv[1]).read_text())['types']
W,=tuple(t['adj'] for t in A8 if all(v.bit_count()==3 for v in t['adj']))
def bit(v,j):return v>>j&1
def nbr(m):return [j for j in range(4) if bit(m,j)]
for fn in sys.argv[2:]:
 S=json.loads(next(x.removeprefix('SEED ') for x in Path(fn).read_text().splitlines() if x.startswith('SEED ')))
 E=S['A']; assert len(E)==4
 pat={}
 for m in range(16):
  I=nbr(m);P=set()
  for J in permutations(range(8),len(I)):
   if any(bit(E[I[i]],I[j])!=bit(W[J[i]],J[j]) for i,j in combinations(range(len(I)),2)):continue
   D=tuple(sum(1<<q for q,j in zip(I,J) if bit(W[t],j)) for t in range(8) if t not in J)
   P.add(tuple(sorted(Counter(D).items())))
  pat[m]=sorted(P)
 def ok(m,C):
  count=Counter()
  for n,r in C.items():count[n&m]+=r
  count[m]-=1
  return any(all(count[p]>=d for p,d in P) for P in pat[m])
 R=json.loads(Path(fn+'.mem.json').read_text())
 out=[r for r in R if all(ok(m,Counter(r)) for m in set(r))]
 print(fn,len(R),'->',len(out),'Wagner slot occupancy')
 Path(Path(fn).stem+'.occ.json').write_text(json.dumps(out))
