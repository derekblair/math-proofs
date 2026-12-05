from itertools import product
from collections import defaultdict
from pathlib import Path
import re,json,sys
Q=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
P=[tuple(Q.index(tuple(sorted((p[i],p[j])))) for i,j in Q) for a,b in product(range(2), repeat=2) for p in [(a,1-a,2+b,3-b)]]
roster=defaultdict(set)
for c0,c1,c2,c3,c4 in product((0,2,3,4), *((0,2,3),)*4):
 c=(c0,c1,c2,c3,c4,0)
 O=[tuple(c[i] for i in p) for p in P]
 F=lambda c:sum(1<<j for j,v in enumerate(c) if v)
 f=min(map(F,O)); canon=min(t for t in O if F(t)==f)
 roster[f].add(''.join(map(str,filter(None,canon))))
D=Path(sys.argv[1]) if len(sys.argv)>1 else Path('at-most-two')
tot=0; totals=defaultdict(int)
for f,C in sorted(roster.items()):
 log=(D/f'{f}.log').read_text()
 assert 'unexpected' not in log
 assert all(f'Fano flag positive signed typed-completion passes mode {b}' in log for b in (0,1)),f
 jobs=defaultdict(dict)
 for g,c,mode,payload in re.findall(r'^(\d+) statuses (\d*) completion mode ([01]) (\{.*\})$',log,re.M):
  assert int(g)==f and c in C and mode not in jobs[c]
  z=json.loads(payload);assert z['cap']==z['whole']==0,(f,c,z)
  jobs[c][mode]=z
 for key in ('nodes','cap','whole'):
  totals[key]+=sum(z[key] for W in jobs.values() for z in W.values())
 totals['max']=max(totals['max'],*(z['max'] for W in jobs.values() for z in W.values()))
 assert set(jobs)==C and all(len(x)==2 for x in jobs.values()),(f, C-set(jobs))
 print(f,len(C))
 tot+=len(C)
print('total',tot,dict(totals))
