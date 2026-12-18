from hashlib import sha256
from pathlib import Path
from itertools import permutations
import sys
bs=Path(sys.argv[1]).read_bytes()
assert sha256(bs).hexdigest()=='92d930731032481c203d5cfbc219245c15c658c5aa51ca550fbf0dfb8f203ac7'
rows=set(); nt=0
P=list(permutations(range(4)))
for line in bs.decode().splitlines():
 h,c=line.split(); f=int(h,16); c=tuple(map(int,c))
 if not all(c[1<<i] for i in range(4)):continue
 prof=[u for u in range(64)if f>>u&1]
 if any(all((f>>(u^d)&1) and (f>>(u^(2*d))&1)for u in prof) for d in (1,4,16,5,17,20)):continue
 nt+=1
 W=[(u&3,u>>2&3,u>>4&3,1^(u&3)^(u>>2&3)^(u>>4&3))for u in prof]
 for p in P:
  t=sum(1<<sum(z[p[i]]<<(2*i) for i in range(3)) for z in W)
  d=tuple(c[sum((m>>i&1)<<p[i] for i in range(4))] for m in range(16))
  rows.add((t,d))
assert nt==1884
print('Full-four K-free canonical',nt,'labelled',len(rows),'width span',min(f.bit_count()for f,c in rows),max(f.bit_count()for f,c in rows))
with open(sys.argv[2],'w') as out:
 for f,c in sorted(rows):print(f'{f:016x}',''.join(map(str,c)),file=out)
