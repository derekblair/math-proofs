from itertools import product
from collections import defaultdict
from pathlib import Path
import re,json,sys
Q=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
P=[tuple(Q.index(tuple(sorted((p[i],p[j])))) for i,j in Q) for a,b in product(range(2), repeat=2) for p in [(a,1-a,2+b,3-b)]]
roster=defaultdict(set)
x=4
for c in product((0,2,3,4),repeat=6):
 if all(c) or c.count(4)!=x:continue
 O=[tuple(c[i] for i in p) for p in P]
 F=lambda c:sum(1<<j for j,v in enumerate(c) if v)
 f=min(map(F,O)); canon=min(t for t in O if F(t)==f)
 roster[f].add(''.join(map(str,filter(None,canon))))

S=Path(sys.argv[1]).read_text()
cases=defaultdict(list)
for f,c,st in re.findall(r'^([0-9]+) statuses ([0-9]+) completion mode 0 ({.*})$',S,re.M):
 z=json.loads(st); assert z['cap']==z['whole']==0
 cases[int(f),c].append(z)
ids={}
for i,v in re.findall(r'^(?:exact seed completion 31 34444 0 |isolated rep complete )([0-9]+) ({.*})$',S,re.M):
 assert int(i) not in ids
 z=json.loads(v);assert z['cap']==z['complete']==0
 ids[int(i)]=z
assert ('31 statuses 34444 fixed-exception signed-isomorphism reps 121') in S
assert set(ids)==set(range(121)),len(ids)
assert set(cases)=={(f,c) for f,cs in roster.items() for c in cs}
for k,v in cases.items():assert len(v)==(7 if k==(31,'34444') else 1),k
assert sum(x['nodes'] for x in cases[31,'34444'])==sum(x['n'] for x in ids.values())
print('31:34444 mode 0 exact representative coverage',len(ids),'nodes',sum(x['n'] for x in ids.values()),'maximum order',max(x['max'] for x in ids.values()))
allstats=[x for v in cases.values() for x in v]
print('all four-high signed configurations',len(cases),'nodes',sum(x['nodes'] for x in allstats),'maximum order',max(x['max'] for x in allstats),'zero cap and whole')
