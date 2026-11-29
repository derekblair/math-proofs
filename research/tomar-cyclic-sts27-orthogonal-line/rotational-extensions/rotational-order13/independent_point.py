from itertools import combinations,product
from pathlib import Path
from collections import Counter,defaultdict
import json,sys
D=Path(sys.argv[1]); root=Path(sys.argv[2]) if len(sys.argv)>2 else Path('terminal.json')
def go(file):
 U=(1<<27)-1
 T=[tuple(map(int,r.split()))for r in file.read_text().splitlines()]
 assert len(T)==117 and Counter(p for t in T for p in combinations(t,2))==Counter(combinations(range(27),2))
 for k in range(13):
  assert sorted(p for t in T[9*k:9*k+9]for p in t)==list(range(27))
  rot=lambda x:26 if x==26 else 13*(x//13)+(x%13+1)%13
  assert {tuple(sorted(map(rot,t)))for t in T[9*k:9*k+9]}==set(T[9*((k+1)%13):9*((k+1)%13)+9])
 bit=[sum(1<<p for p in t)for t in T]
 byP=[[b for b,t in enumerate(T)if i in t]for i in range(27)]
 def sh(x):return (x*2)%8192+(x>>12)
 def rep(x):
  seq=[x]
  for _ in range(12):seq.append(sh(seq[-1]))
  assert len(set(seq))==13
  return min(seq)
 SET={sum(1<<i for i in cs)for cs in combinations(range(13),4)}
 keep={m for m in SET if rep(m)==m}
 assert len(keep)==55
 lsb=lambda M:(M&-M).bit_length()-1
 hist=defaultdict(list);pcs=0
 def cover(points,B,L):
  nonlocal pcs
  if points==0:
   pcs+=1
   if L.bit_count()==9 and (L^8191) in keep:hist[L^8191].append(B)
   return
  i=lsb(points)
  for b in byP[i]:
   u=bit[b]
   if (u&points)==u:cover(points^u,B|(1<<b),L|(1<<(b//9)))
 cover(U,0,0)
 terms=[]
 for m,Q in sorted(hist.items()):
  if len(Q)<9:continue
  expected=sum(1<<i for i in range(117)if not (m>>(i//9)&1))
  used=0
  for x in Q:used|=x
  if used!=expected:
   terms.append(dict(f=file.name,mask=m,count=len(Q),status='BLOCKED',block=lsb(expected&~used),uncovered=(expected&~used).bit_count()))
  else:
   def fact(rest,C):
    if rest==0:return C
    anchor=rest&-rest
    for q in Q:
     if q&anchor and q&rest==q:
      y=fact(rest^q,C+[q])
      if y is not None:return y
    return None
   C=fact(expected,[])
   if C is None:terms.append(dict(f=file.name,mask=m,count=len(Q),status='NO_FACTOR'))
   else:terms.append(dict(f=file.name,mask=m,count=len(Q),status='POSITIVE',rows=[[i for i in range(117)if u>>i&1]for u in C]))
 print(file.name,pcs,len(hist),max((len(Q)for Q in hist.values()),default=0),len(terms),flush=True)
 return pcs,len(hist),terms
allstats=Counter(); result=[]
for f in sorted(D.glob('*.sts')):
 p,q,Z=go(f);result+=Z;allstats.update(dict(files=1,pcs=p,nonempty=q))
assert allstats['files']==657 and allstats['nonempty']==345
assert [(r['f'],r['mask'],r['count'],r['status'])for r in result]==[
 ('000560.sts',177,12,'BLOCKED'),('000583.sts',177,648,'POSITIVE'),('000584.sts',177,24,'BLOCKED'),('000640.sts',177,24,'BLOCKED'),('000642.sts',177,24,'BLOCKED')]
assert [(r['block'],r['uncovered'])for r in result if r['status']=='BLOCKED']==[(10,36),(26,3),(17,13),(10,15)]
print('PASS exact point-first enumeration',dict(allstats),'terminal mask reps',[(r['f'],r['mask'],r['status']) for r in result])
root.write_text(json.dumps(result,separators=(',',':')))
