from itertools import permutations
import json
from pathlib import Path
W={tuple(sorted(json.loads(l))) for l in Path('doubleK4.jsonl').read_text().splitlines()}
assert len(W)==2160
K0={0,3,5,6};K1={248,251,253,254}
maps=[]
for a in permutations(range(3)):
 for b in permutations(range(3,8)):
  p=a+b
  m=[sum(((x>>i)&1)<<p[i] for i in range(8)) for x in range(256)]
  for t in K0:
   if {m[x]^t for x in K1}==K1:maps.append([x^t for x in m])
rows=[]
while W:
 w=min(W)
 cls={tuple(sorted(m[x] for x in w)) for m in maps}
 assert cls<=W
 W.difference_update(cls)
 rows.append((len(cls),w))
print('orbits',len(rows),'sizes',[n for n,w in rows])
Path('doubleReps.jsonl').write_text(''.join(json.dumps(w)+'\n' for n,w in rows))
