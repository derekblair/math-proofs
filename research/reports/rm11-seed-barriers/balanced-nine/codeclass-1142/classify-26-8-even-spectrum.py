from collections import Counter
from hashlib import sha256, md5
from pathlib import Path
from zipfile import ZipFile
import json,sys
p=Path(sys.argv[1])
assert md5(p.read_bytes()).hexdigest()=='0b3d0597b4c4ccc1f67f1692f6c0bf37'
target='MDPI_Optimal codes hulls_groups/GF_2/26_8_10_aut.2_m'
Q=Counter(); C=Counter()
W={(72,60,40,83),(76,48,52,79),(80,36,64,75)} # distribution in weights 10,12,14,16
keep=[]
with ZipFile(p) as f, f.open(target) as g:
 for l in g:
  if not l.startswith(b'?'):continue
  params=list(map(int,l[1:].split()))
  assert params[:3]==[8,26,2]
  Q['rows']+=1
  raw=[next(g).strip() for i in range(8)]
  assert all(len(z)==26 and set(z)<={48,49} for z in raw)
  rows=list(map(lambda z:int(z,2),raw))
  if any(r.bit_count()%2 for r in rows):continue
  Q['even']+=1
  points=[sum(((r>>i)&1)<<j for j,r in enumerate(rows)) for i in range(26)]
  if len(set(points))!=26 or 0 in points:continue
  Q['projective even']+=1
  code=[0]
  for r in rows:code.extend(w^r for w in code[:])
  freq=Counter(w.bit_count() for w in code)
  assert freq[0]==1 and min(k for k in freq if k)>0 and min(k for k in freq if k)==10
  if max(freq)>16:continue
  Q['admissible weights']+=1
  key=tuple(freq[w] for w in (10,12,14,16));C[key]+=1
  if key in W:
   Q['anchored profile']+=1
   keep.append({'record_number':Q['rows'],'profile':key,'points':points,'rows':[r.decode() for r in raw]})
print('counts',Q)
print('all restricted four-weight profiles',sorted(C.items()))
print('anchored profiles that exist',Counter(tuple(k['profile']) for k in keep))
print('retained distinct published records',len(keep))
Path('restricted-26-8-10.json').write_text(json.dumps(keep,separators=(',',':'))+'\n')
