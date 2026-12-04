from pathlib import Path
import json
from collections import Counter
census=[('A0',48,3),('A2',138,8),('B',28,12),('C0',0,0),('C1',5,18),('D',154,2)]
keys=[(k,i,j) for k,h,o in census for i in range(h) for j in range(o)]
comparisons=[]
for f in ['ROOT-primary.log','ROOT-cold.log']:
 rows=[json.loads(l) for l in Path(f).read_text().splitlines()]
 typ=[r for r in rows if 'hi' in r]
 assert [(r['k'],r['hi'],r['oi']) for r in typ]==keys
 assert all(not r['cap'] and r['w'] is None for r in typ)
 h=Counter();roots=Counter();passes=Counter()
 for d in typ:
  h[d['k']]+=d['H'];roots[d['k']]+=d['roots'];passes[d['k']]+=d['eligible']
 assert [h[k] for k,_,_ in census]==[27,60,13,0,22,26]
 assert sum(passes.values())==1 and sum(r['pairs'] for r in typ)==3
 keep=[(r['k'],r['hi'],r['oi']) for r in typ if r['eligible']]
 assert keep==[('D',150,1)]
 if f=='ROOT-cold.log':assert [roots[k] for k,_,_ in census]==[306,736,123,0,30,122]
 comparisons.append(typ)
 with open(f.replace('.log','.normalized.jsonl'),'w') as out:
  for d in typ:
   d.pop('ms')
   out.write(json.dumps(d,sort_keys=True,separators=(',',':'))+'\n')
assert all(a['H']==b['H'] and a['nodes']==b['nodes'] for a,b in zip(*comparisons))
raw=json.loads(Path('eg-arm63-pure-profile5-c3-positive-control.json').read_text())
A=[set() for _ in range(54)]
edges=raw['W']['E'];assert len(edges)==75
for x,y in edges:
 assert (17<=x<42)!=(17<=y<42) and y not in A[x]
 A[x].add(y);A[y].add(x)
assert [len(A[v]) for v in range(17)]==[3]*17
assert all(len(A[v])==3 for v in range(17,42))
assert all(len(A[v])==2 for v in range(42,54))
assert Counter(sum(w>=42 for w in A[v]) for v in range(17,42))==dict(enumerate([5,17,2,1]))
assert Counter(''.join(str(j) for j in sorted(sum(w>=42 for w in A[v]) for v in A[u])) for u in range(17))=={'001':1,'011':11,'012':2,'111':3}
def cycle(k):
 def go(a,u,Q):
  if len(Q)==k:return a in A[u]
  return any(w>a and w not in Q and go(a,w,Q+[w]) for w in A[u])
 return any(go(a,a,[a]) for a in range(54))
assert not cycle(4) and not cycle(6) and cycle(8)
print('1982 products each; 148 skeletons; 1317 cold root assignments; sole mateable base rejected in 3 pairing nodes')
print('literal weakened control: 54 vertices, 75 edges, exact signature and line profile; C8 and no C4/C6')
