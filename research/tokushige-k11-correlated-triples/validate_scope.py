from pathlib import Path
from collections import Counter
import sys
base=Path(sys.argv[1]); res,split,prev=map(Path,sys.argv[2:])
counts={q:int(b) for q,b in map(str.split,res.read_text().splitlines())}
used={l.split()[1] for l in split.read_text().splitlines() if l.split()[0] in ('one','23')}
assert len(used)==98
for f in ('ONE-POSITIVE.tsv','PAIR-POSITIVE.tsv'):
  for l in (prev/f).read_text().splitlines():
    q,w,*_=l.split()
    assert q not in used and counts[q]==int(w)
    used.add(q)
assert len(used)==126
def verify(filename,k):
  total=0; n=0
  for line in (base/filename).read_text().splitlines():
    q,w,yes,selected,loops,mass,bound=line.split()
    shape=list(map(int,q.split(',')))
    parts=list(map(int,selected.split(',')))
    assert len(parts)==k and not (Counter(parts)-Counter(shape))
    assert yes=='yes' and sum(shape)==34 and int(loops)>0 and 0<=int(bound)<int(mass)
    residues=[a%3 for a in parts]
    assert residues==[1,2] if k==2 else len(set(residues))==1 and residues[0]!=0
    assert counts[q]==int(w) and q not in used
    used.add(q);total+=int(w);n+=1
  return n,total
pair,trip=[verify(f,k) for f,k in [('POSITIVE.tsv',2),('TRIPLE-ALL.tsv',3)]]
assert pair==(18,145818) and trip==(16,273024)
coverage=114882138+pair[1]+trip[1]
remain=sum(counts.values())-sum(counts[q] for q in used)
assert coverage+remain==118030185
print('pair',pair,'triple',trip,'verified',coverage,'remaining',remain)
