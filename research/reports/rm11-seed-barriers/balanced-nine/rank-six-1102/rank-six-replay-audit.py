from pathlib import Path
from hashlib import sha256
from collections import Counter
import re
root=Path(__file__).parent
files=[]
for mode,sub in [('half','replay-half'),('zero','replay')]:
 n=m=0; R=Counter(); U=Counter()
 for l in (root/(mode+'.manifest')).read_text().splitlines():
  fields=l.split()[1:]; k=int(fields[0]); assert k in (8,10,12)
  for j in (0,1):
   f=root/sub/('-'.join(fields)+f'.{j}.out')
   if not f.is_file():U[k,j]+=1;continue
   raw=f.read_bytes();s=raw.decode()
   assert s.startswith(f'k={k} paired={j} ')
   A=re.findall(r'^p=([0-9]+) capacity=([0-9]+) means=([0-9]+)$',s,re.M)
   assert [int(i) for i,t,v in A]==list(range(j,2))
   assert not any(int(v) for i,t,v in A) and not re.search(r'^live ',s,re.M)
   R[k,j]+=1
   rel=f.relative_to(root)
   print('terminal',rel,sha256(raw).hexdigest())
   files.append(str(rel))
 print(mode,'terminal',sorted(R.items()),sum(R.values()),'other',sorted(U.items()),sum(U.values()))
(root/'terminal-files.txt').write_text(''.join(f+'\n' for f in files))
