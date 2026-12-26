from itertools import product
from collections import defaultdict
from pathlib import Path
import re,json,sys
Q=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
P=[tuple(Q.index(tuple(sorted((p[i],p[j])))) for i,j in Q) for a,b in product(range(2), repeat=2) for p in [(a,1-a,2+b,3-b)]]
roster=defaultdict(set)
x=3
for c in product((0,2,3,4),repeat=6):
 if all(c) or c.count(4)!=x:continue
 O=[tuple(c[i] for i in p) for p in P]
 F=lambda c:sum(1<<j for j,v in enumerate(c) if v)
 f=min(map(F,O)); canon=min(t for t in O if F(t)==f)
 roster[f].add(''.join(map(str,filter(None,canon))))

S=Path(sys.argv[1]).read_text()
W={}
for f,c,d in re.findall(r'^([0-9]+) statuses ([0-9]+) completion mode 0 ({.*})$',S,re.M):
 assert (int(f),c) not in W,(f,c)
 r=json.loads(d);assert r['cap']==r['whole']==0,(f,c,r)
 W[int(f),c]=r
assert set(W)=={(f,c) for f,cs in roster.items() for c in cs}
print('all three-high signed configurations',len(W),'nodes',sum(x['nodes'] for x in W.values()),'maximum order',max(x['max'] for x in W.values()),'zero cap and whole')
