from itertools import permutations,combinations,product
from pathlib import Path
import json,sys
master=sys.argv[1]
A=json.loads(Path('PG-SEED.jsonl').read_text())
B=next(json.loads(x) for i,x in enumerate(open(master)) if i==572)
E=list(combinations(range(8),2));eid={e:i for i,e in enumerate(E)}
R=(3,5,9)
F=lambda W,k:[v for i,v in enumerate(E) if W['complementMatchingMasks'][k]>>i&1]
orig=[F(A,i) for i in range(4)];dst={tuple(F(B,i)):i for i in range(4)}
rankmap={}
for i,l in enumerate(open(master)):
 x=json.loads(l)
 if x['cubicEdgeMask']==B['cubicEdgeMask']:
  key=(tuple(x['complementMatchingMasks']),tuple(x['rectangleCodes']))
  rankmap[key]=i
ct=[0,0,0];hits=set()
def images(p,order):
 yy=[None]*3
 for k,r in enumerate(R):
  C=sum(1<<order[i] for i in range(4) if r>>i&1);out=C if C in R else 15^C;t=R.index(out)
  a=A['rectangleCodes'][k]
  f=lambda e:tuple(sorted(p[i] for i in e))
  xyz=[eid[f(E[a>>(5*i)&31])] for i in range(4)]
  yy[t]=[sum(xyz[(((i%2)<<1)|(i>>1) if C!=out else i)^u]<<(5*i) for i in range(4)) for u in range(4)]
 return yy
for p in permutations(range(8)):
 f=lambda e:tuple(sorted(p[i] for i in e))
 if sum(1<<eid[f(e)] for i,e in enumerate(E) if A['cubicEdgeMask']>>i&1)!=B['cubicEdgeMask']:continue
 ct[0]+=1
 order=[dst.get(tuple(sorted(map(f,q)))) for q in orig]
 if None not in order:
  ct[1]+=1; yy=images(p,order)
  if all(c in y for c,y in zip(B['rectangleCodes'],yy)):ct[2]+=1
 ff=[sum(1<<eid[f(e)] for e in M) for M in orig]
 fs=tuple(sorted(ff)); yy=images(p,[fs.index(x) for x in ff])
 for a in product(*yy):
  if (fs,a) in rankmap:hits.add(rankmap[fs,a])
assert ct==[1152,192,0] and hits=={575}
print('PG to rank572 transports (cubic, factors, rectangles):',ct)
print('Canonical PG chart rank:',next(iter(hits)))
