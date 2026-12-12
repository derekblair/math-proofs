from pathlib import Path
from collections import Counter
import json
caps={3:2,4:4,5:17,6:108,7:1343,8:25096}
expected={8:(11848,186245376,185340041,797350,107985),
 9:(10292,110629632,101415246,8067320,1147066),
 10:(6399,42275232,29173031,11458144,1644057),
 11:(2896,10441792,4723714,5086955,631123),
 12:(984,1689264,494846,1087810,106608),
 13:(249,172736,34205,130503,8028),
 14:(49,11144,1719,9141,284),
 15:(7,392,69,323,0)}
scores={9:(1147066,731731,316219,99116,24),
 10:(1644057,1072266,484124,87667,64),
 11:(631123,386934,197606,46583,94),
 12:(106608,59009,30654,16945,119)}
def receipt(p):
 x=json.loads(Path(p+'.log').read_text())
 y=[json.loads(z) for z in Path(p+'-OPEN.ndjson').read_text().splitlines()]
 assert x['target']==32 and x['raw']>=x['distinct'] and x['open']==len(y)
 assert x['distinct']==x['open']+sum(t[0] for t in x['acc'].values())
 assert x['checked']==sum(t[1] for t in x['acc'].values())
 for h,t in x['acc'].items():assert t[1]==caps[int(h)]*t[0]
 return x,y
proof={i:[] for i in range(2,17)}
for l,vals in expected.items():
 p=Path(f'M32-L{l}.log').read_text().splitlines()[-1].split()
 assert p[0]=='COMPLETE' and tuple(map(int,p[1:]))==vals
 n,w,g,d,r=vals
 assert n==len(Path(f'SK{l}.txt').read_text().splitlines()) and w==g+d+r
 proof[l].append('coarse')
anti=json.loads(Path('ANTI32.log').read_text())
assert anti==dict(underlying=48629,all=1297,direct=1090,H={'4':190,'5':9,'6':8},checks=1777,missing=0)
assert Path('ANTIDIRECTED-M32-MISSING.json').read_text()=='[]'
proof[7].append('weighted+balanced antidirected')
for l in (2,3,4,5,6):proof[l].append('weighted integral few-leaf')
proof[16].append('signed score-star')
H6=[]; H7=[]; F=[]
for j in range(16):
 p,q=f'M32-L8-S{j}-H6',f'M32-L8-S{j}-H7'
 x,u=receipt(p);y,v=receipt(q)
 assert all(z['i']%16==j for z in u+v)
 assert y['raw']==y['distinct']==x['open']
 assert {r['key'] for r in v}<={r['key'] for r in u}
 H6.append(x);H7.append(y);F+=v
assert sum(m['raw'] for m in H6)==107985 and sum(m['distinct'] for m in H6)==97934
assert sum(m['checked'] for m in H6)==780003 and sum(m['open'] for m in H6)==118
assert sum(m['checked'] for m in H7)==151759 and len(F)==5
x,v=receipt('M32-L8-H8')
assert (x['raw'],x['distinct'],x['checked'],x['open'])==(5,5,125480,0)
assert [f"{r['i']} {r['m']}" for r in F]==Path('M32-L8-H8-IN.txt').read_text().splitlines()
proof[8].append('h3..8')
for l,t in scores.items():
 p=f'M32-L{l}-SCORE-REPAIR'
 x=Path(p+'.log').read_text().split()
 assert x[0]=='SCORE-PREFIX' and tuple(map(int,x[1:]))==t
 assert t[0]==sum(t[1:4])==expected[l][-1]
 a,v=receipt(p+'-H7')
 b,c=receipt(p+'-H8')
 assert a['raw']==t[3] and b['raw']==b['distinct']==a['open'] and b['open']==0
 assert [f"{r['i']} {r['m']}" for r in v]==Path(p+'-H8-IN.txt').read_text().splitlines()
 proof[l].append('score/repair+h3..8')
 print(l,t[3],a['distinct'],a['checked'],a['open'],b['checked'])
for l,n,k in [(13,7973,33968),(14,247,988)]:
 a,v=receipt(f'M32-L{l}-H6')
 assert (a['raw'],a['distinct'],a['checked'],a['open'])==(expected[l][-1],n,k,0)
 proof[l].append('h3..6')
assert expected[15][-1]==0
assert all(proof.values())
S=Path('B17-SIGNED-ORBIT-COUNT.log').read_text().splitlines()[-1]
assert S=='TOTAL 48629 1166732814 14830 583373822'
print('SUMNER-ORDER17-ACTUAL32-ALL-LEAF-STRATA-EXACT-PASS',48629,583373822)
