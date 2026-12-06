from pathlib import Path
from itertools import permutations
import sys
R,roster,splits,*paths=map(Path,sys.argv[1:])
C={tuple(map(int,l.split(','))) for l in roster.read_text().splitlines()}
seen={l.split()[1] for l in splits.read_text().splitlines() if l.split()[0] in ('one','23')}
for path in paths:
 seen.update(l.split()[0] for l in Path(path).read_text().splitlines())

from collections import Counter
from itertools import combinations
def eligible(q):
  parts=[(s,t,k) for s,t in permutations(range(len(q)),2) for k in range(1,q[t]+1)]
  o=set()
  for (i,j,r),(k,l,s) in combinations(parts,2):
    if len({i,j,k,l})!=4:continue
    x=q.copy();x[i]-=1;x[j]-=r;x[k]-=1;x[l]-=s;x.extend((1+r,1+s))
    target=tuple(sorted(y for y in x if y))
    if target in C:
      # A pair of existing singletons with full partners is the older rule.
      if q[i]==q[k]==1 and r==q[j] and s==q[l]:continue
      o.add((i,j,r,k,l,s))
  return o
stats=[0,0,0]
for line in R.read_text().splitlines():
 qS,w=line.split()
 if qS in seen:continue
 q=list(map(int,qS.split(',')))
 sig=eligible(q)
 if sig:
  stats[0]+=1;stats[1]+=int(w);stats[2]+=len(sig)
  print(qS,w,';'.join(','.join(map(str,e)) for e in sorted(sig)),sep='\t')
print(stats,file=__import__('sys').stderr)
