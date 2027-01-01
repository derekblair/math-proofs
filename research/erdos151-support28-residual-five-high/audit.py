from itertools import product
from collections import defaultdict
from pathlib import Path
import re,json,sys
Q=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
P=[tuple(Q.index(tuple(sorted((p[i],p[j])))) for i,j in Q) for a,b in product(range(2), repeat=2) for p in [(a,1-a,2+b,3-b)]]
roster=defaultdict(set)
x=int(sys.argv[2]) if len(sys.argv)>2 else 0
for c in product((0,2,3,4),repeat=6):
 if all(c) or c.count(4)!=x:continue
 O=[tuple(c[i] for i in p) for p in P]
 F=lambda c:sum(1<<j for j,v in enumerate(c) if v)
 f=min(map(F,O)); canon=min(t for t in O if F(t)==f)
 roster[f].add(''.join(map(str,filter(None,canon))))
D=Path(sys.argv[1])
cases=defaultdict(dict); totals=defaultdict(int)
for p in ([D] if D.is_file() else sorted(D.glob('*.log'))):
 log=p.read_text()
 assert D.is_file() or all(f'Fano flag positive signed typed-completion passes mode {b}' in log for b in (0,1)),p
 for g,c,mode,payload in re.findall(r'^(\d+) statuses (\d*) completion mode ([01]) (\{.*\})$',log,re.M):
  f=int(g); assert c in roster[f] and mode not in cases[f,c],(p,f,c,mode)
  z=json.loads(payload);assert z['cap']==z['whole']==0,(f,c,z)
  cases[f,c][mode]=z
  totals['nodes']+=z['nodes'];totals['max']=max(totals['max'],z['max'])
for f,C in sorted(roster.items()):
 assert {c for g,c in cases if g==f}==C,(f,C-{c for g,c in cases if g==f})
 assert all(len(cases[f,c])==2 for c in C),f
 print(f,len(C))
print('total',len(cases),totals['nodes'],'nodes, max order',totals['max'],'zero cap and whole')
