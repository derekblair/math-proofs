import json, collections, math
from pathlib import Path
rows=collections.defaultdict(list)
tot=[0,0,0]
for p in sorted(Path('ear-rows').glob('*.log')):
 d=json.loads(p.read_text()); assert not d['capped'] and not d['witness'] and len(d['rows'])==1
 r=d['rows'][0]; key=tuple(r[k] for k in ('mL','mR','t')); a,b,c=(r[k] for k in ('first','past','ordinal'))
 assert r['seeds']==d['seeds']==b-a
 rows[key].append((a,b,c))
 for idx,k in enumerate(('seeds','nodes','lookups')):tot[idx]+=d[k]
assert len(rows)==36 and tot==[3480,236788,16125086]
for i in range(3):
 for j in range(3):
  for t in range(4):
   expected=math.comb(5,t)*sum(math.comb(10-i-j,3-t-k) for k in range(4-t))
   pos=0
   for a,b,c in sorted(rows[i,j,t]):
    assert a==pos and c==expected
    pos=b
   assert pos==expected
print('ear',len(rows),len(list(Path('ear-rows').glob('*.log'))),tot)
no=[]
for e in range(7):
 for t in range(4):
  z=json.loads(Path(f'noear-rows/{e}-{t}.log').read_text())
  assert not z['halt'] and not z['W']
  assert all(r['e2']==e and r['t']==t for r in z['by'])
  no.append([z['seedCount'],sum(r['rejectedSeed'] for r in z['by']),z['totalNodes'],z['oracle']])
tot=[sum(col) for col in zip(*no)]
assert tot==[15300,5027,104569,2621814]
print('no-ear',len(no),tot)
