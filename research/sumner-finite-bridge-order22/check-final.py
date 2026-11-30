from collections import Counter
from pathlib import Path
import json

def load(file):return json.loads(Path(file).read_text())
S,W,U,T=map(load,['SHALLOW.json','WIDE.json','RESIDUES.json','COLLISION-ROUTE.json'])
assert not S['pending'] and S['total']==5942177 and S['filtered']==1
assert S['total']==S['direct']+S['adaptive']+len(U)
assert not W['open'] and len(U)==S['residues']==len(W['result'])
assert sorted(r['key'] for r in U)==sorted(r['key'] for r in W['result'])
assert all(r['checked']=={7:1343,8:25096,9:912356}[r['h']] and r['L']>=0 and r['R']>=0 and r['h']+r['L']+r['R']==41 for r in W['result'])
assert W['checked']==sum(r['checked'] for r in W['result'])
assert len(T)==4 and len({r['key'] for r in T})==4 and all(r['bound']<=41 for r in T)
a=Counter()
for where,n in S['adaptiveByShard'].items():a[int(where.split('/')[1])]+=n
a.update(r['h'] for r in W['result'])
strict=5942175
assert strict==S['direct']-2+S['adaptive']+len(U)
checks=S['comparisons']+W['checked']
assert checks==sum(n*{3:2,4:4,5:17,6:108,7:1343,8:25096,9:912356}[h] for h,n in a.items())
print(json.dumps(dict(strict=strict,direct=S['direct']-2,adaptive=S['adaptive']+len(U),
                      adaptiveComparisons=checks,heights=dict(sorted(a.items())),
                      combined=strict+1423474,wider=W['result']),indent=2))
