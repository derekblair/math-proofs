"""Audit disjoint residue shards, with stronger exact search for shards 4 and 5."""
from pathlib import Path
from collections import Counter
num=(200,164,168,132,332,396,120,116,160,324,328,88,92,192,192,156)
reduced={4:95,5:113}
root=Path('logs')
assert {p.name for p in root.glob('*.log')}=={f'{i}.log'for i in range(16)}
nodes=zeronodes=zeroleaves=leaves=0
statuses=Counter()
for j in range(16):
 L=(root/f'{j}.log').read_text().splitlines()
 assert L[:2]==['LINES 1218','UNLABELLED 10'],(j,L[:3])
 if j in reduced:
  a=L[-2].split()
  assert a[:4]==['PATTERNS','115','FANS',str(reduced[j])]
  assert len(a)==8 and a[4]=='ZNODES' and a[6]=='ZLEAVES'
  zeronodes+=int(a[5]);zeroleaves+=int(a[7])
 else:assert L[-2]==f'PATTERNS 115 FANS {num[j]}'
 assert len([x for x in L if x.startswith('DONE ')])==1 and L[-1].startswith('DONE '),(j,L[-2:])
 _,n,l,*rest=L[-1].split()
 jnodes,jleaves=int(n),int(l)
 nodes+=jnodes;leaves+=jleaves
 result=Counter()
 for x in rest:
  k,v=map(int,x.split(':'))
  assert 0<=k<=13 and v>0,(j,k,v)
  result[k]+=v
 assert sum(result.values())==jleaves
 statuses.update(result)
 print(j,'reduced' if j in reduced else 'baseline',jnodes,jleaves,sorted(result.items()))
print('PASS 16 disjoint shards; zero-stage nodes/leaves',zeronodes,zeroleaves,
      'ambient nodes/leaves',nodes,leaves,'statuses',sorted(statuses.items()))
