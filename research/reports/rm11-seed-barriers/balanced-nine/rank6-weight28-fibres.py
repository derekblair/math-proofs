from collections import Counter
from itertools import permutations
from pathlib import Path
def xor(xs):
 r=0
 for x in xs:r^=x
 return r
def code(f):
 S=[y for y in range(64) if f>>y&1]
 overlap=[sum(f>>(y^r)&1 for y in S) for r in range(64)]
 plane=[0]+[x for x in range(1,64) if overlap[x]==24]
 assert len(plane)==4 and xor(plane)==0
 proj=lambda y:min(y^p for p in plane)
 fibers={y:sum(f>>(y^p)&1 for p in plane) for y in range(64) if proj(y)==y}
 assert Counter(fibers.values())=={0:6,1:4,4:6}
 four=[y for y,v in fibers.items() if v==1]
 full={y for y,v in fibers.items() if v==4}
 assert proj(xor(S))==proj(xor(four))!=0
 best=1<<16
 for origin,*R in permutations(four):
  basis=[x^origin for x in R]
  X=[xor(basis[j] for j in range(3) if k>>j&1) for k in range(8)]
  assert len({proj(i) for i in X})==8
  for fourth in fibers:
   if fourth in {proj(i) for i in X}:continue
   Y=[proj(i^origin) for i in X+[fourth^y for y in X]]
   assert len(set(Y))==16
   best=min(best,sum(1<<i for i,x in enumerate(Y) if x in full))
 return best
counts=Counter()
for l in Path('rank6-low-catalog.out').read_text().splitlines():
 w=l.split()
 if len(w)==5 and w[:2]==['10','28']:
  counts[code(int(w[-1],16))]+=1
print({f'{k:04x}':v for k,v in counts.items()})
assert counts=={0x18e8:245}
