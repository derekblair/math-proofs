"""Extract an independently specified positive control from PG(3,3)."""
from itertools import product, combinations
import json
from pathlib import Path
def norm(v):
 b=next(e for e in v if e)
 return tuple(b*x%3 for x in v)
P=sorted({norm(p) for p in product(range(3),repeat=4) if any(p)})
ix={p:i for i,p in enumerate(P)}
B=set()
for u,v in combinations(P,2):
 a,b=ix[u],ix[v]
 line=[a,b]+[ix[norm(tuple((x+k*y)%3 for x,y in zip(u,v)))] for k in [1,2]]
 B.add(tuple(sorted(line)))
assert len(P)==40 and len(B)==130
labels=[sum(1<<i for i,x in enumerate(q) if x==0) for q in P]
zeros=[i for i,l in enumerate(labels) if l==0]
Z={i:z for z,i in enumerate(zeros)};E=list(combinations(range(8),2))
d=[3,5,6,9,10,12]
twins={p:(s,j) for s in d for j,p in enumerate(i for i,l in enumerate(labels) if l==s)}
a=[[] for _ in range(4)]; rectangles={s:[None]*4 for s in [3,5,9]}
out=[]
for line in sorted(B):
 labs=[labels[x] for x in line]
 shared=15
 for l in labs:shared&=l
 if shared:continue
 withzero=[Z[x] for x in line if x in Z]
 if len(withzero)<2:out.append(line);continue
 assert len(withzero)==2
 e=E.index(tuple(sorted(withzero)))
 notzero=[x for x in line if x not in Z]
 if sorted(labels[x].bit_count() for x in notzero)==[1,3]:
  q=next(x for x in notzero if labels[x].bit_count()==1)
  a[labels[q].bit_length()-1].append((e,q))
 else:
  x,y=sorted(notzero,key=lambda x:0 if labels[x] in rectangles else 1)
  u,i=twins[x]; v,j=twins[y]
  assert u^v==15 and rectangles[u][2*i+j] is None
  rectangles[u][2*i+j]=e
fs=[]; single={}
for p,T in enumerate(a):
 assert len(T)==4
 T.sort(); fs.append(sum(1<<e for e,_ in T))
 for i,(_,x) in enumerate(T):single[x]=4*p+i
r=[sum(e<<(5*k) for k,e in enumerate(rectangles[s])) for s in [3,5,9]]
h=sum(1<<e for rr in rectangles.values() for e in rr)
lines=[]
for line in out:
 z=[Z[x] for x in line if x in Z]
 ss=sorted(single[x] for x in line if x in single)
 if not z:
  assert len(ss)==4;lines.append(dict(kind="1111",points=ss))
 else:
  assert len(z)==1 and len(ss)==2
  s,j=twins[next(x for x in line if x in twins)]
  lines.append(dict(kind="0112",points=[z[0],2*s+j,*ss]))
assert len(lines)==56
Path("PG-SEED.jsonl").write_text(json.dumps(dict(cubicEdgeMask=h,complementMatchingMasks=fs,rectangleCodes=r),separators=(",",":"))+"\n")
Path("PG-SAMPLE.jsonl").write_text(json.dumps(dict(i=0,status="exterior",lines=lines),separators=(",",":"))+"\n")
