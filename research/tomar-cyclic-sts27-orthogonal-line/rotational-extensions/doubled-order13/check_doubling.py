from pathlib import Path
from itertools import combinations
from collections import defaultdict,Counter
import sys
D=Path(sys.argv[1]); allstats=Counter(); lines=0; max_trans=0; L=[]
for f in sorted(D.glob('*.sts')):
 T=[tuple(map(int,r.split()))for r in f.read_text().splitlines()]
 assert Counter((u,v)for t in T for u,v in combinations(t,2))==Counter(combinations(range(27),2))
 assert all(sorted(x for t in T[i:i+9]for x in t)==list(range(27))for i in range(0,117,9))
 assert Counter(t for t in T if max(t)<13).total()==26
 B=[sum(1<<i for i in b)for b in T]
 at=[[i for i,b in enumerate(B)if b>>j&1]for j in range(27)]
 p=Counter(); req=[sum(1<<i for i in range(9*j,9*j+9))for j in range(13)]
 witnesses=defaultdict(list)
 def go(M,C,BC):
  if not M:
   assert BC.bit_count()==9
   p['parallel']+=1
   if C.bit_count()==9:witnesses[C].append(BC)
   return
  v=(M&-M).bit_length()-1
  for i in at[v]:
   if M&B[i]==B[i]:go(M^B[i],C|1<<(i//9),BC|1<<i)
 go((1<<27)-1,0,0)
 p['masks']=len(witnesses)
 for mask,V in witnesses.items():
  p['total-trans']+=len(V);p['max-trans']=max(p['max-trans'],len(V))
  if len(V)<9:continue
  p['large']+=1
  L.append((f.name,tuple(i for i in range(13)if not mask>>i&1),len(V)))
  K=0; U=sum(req[i]for i in range(13)if mask>>i&1)
  for v in V:K|=v
  if K!=U:continue
  p['union-pass']+=1
  def rc(M):
   if not M:return True
   p=M&-M
   return any(rc(M^t)for t in V if t&p and t&M==t)
  if rc(U):p['orthos']+=1
 max_trans=max(max_trans,p['max-trans'])
 allstats.update(p);lines+=p['orthos']
 print(f.name,' '.join(f'{k}={v}'for k,v in sorted(p.items())))
print('total',sum(1 for _ in D.glob('*.sts')),'sum-fields',dict(allstats),'positive lines',lines)

assert dict(allstats)=={'parallel':32630,'masks':364,'total-trans':507,'max-trans':22,'large':13}
assert lines==0 and max_trans==12 and len(L)==13
assert {n for n,_,_ in L}=={'0026.sts'} and {z for _,_,z in L}=={12}
assert {A for _,A,_ in L}=={tuple(sorted((x+d)%13 for x in (0,1,5,11)))for d in range(13)}
print('PASS 13 high-count masks form one translation orbit; true maximum per mask =',max_trans)
