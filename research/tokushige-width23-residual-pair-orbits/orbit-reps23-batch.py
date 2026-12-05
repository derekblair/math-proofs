from pathlib import Path
from collections import defaultdict
import hashlib
rows=defaultdict(list)
for line in Path("REP-ORBITS-PENDING23.roster").read_text().splitlines():
 w,p,i,j=line.split()
 assert f'check23-no11-{w}/' in p
 rows[w].append((int(i),int(j)))
d=Path("orbit-reps23-chunks");d.mkdir(exist_ok=True)
for w,L in sorted(rows.items()):
 assert len(L)==len(set(L))
 for lo in range(0,len(L),256):
  name=f"{w}-{lo//256:05}"
  group=L[lo:lo+256]
  content="key 0 orbit-representative input\n"+"".join(f"{i} {j}\n" for i,j in group)
  (d/(name+".input")).write_text(content)
  print(name,len(group),hashlib.sha256(content.encode()).hexdigest())
