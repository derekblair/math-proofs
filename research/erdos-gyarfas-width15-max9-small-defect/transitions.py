from itertools import product
from collections import defaultdict,Counter
from pathlib import Path
from functools import lru_cache
words={tuple(map(int,w)):int(m) for w,a,b,c,m in map(str.split,Path('REPLAY.log').read_text().splitlines()) if int(m)}
sizes=(5,6,7,9)
V=[]
for s,a,b,c in product(range(2),sizes,sizes,sizes):
 if a==5: continue
 l=(a,b) if s==0 else (b,a)
 r=(a,c) if s==0 else (c,a)
 V.append((l,r,s))
flip={v:(v[0][::-1],v[1][::-1],1-v[2]) for v in V}
nxt={v:[w for w in V if v[1]==w[0]] for v in V}
T=defaultdict(list)
for a in V:
 for b in nxt[a]:
  for c in nxt[b]:
   l,r,s=b
   w=(l[s],l[1-s],r[1-s],a[0][1-a[2]],c[1][1-c[2]])
   m=(a[2]==s)+2*(c[2]==s)
   if words.get(w,0)>>m&1:
    T[a,b].append((b,c))
by_seams=Counter(); low=Counter()
for v in tuple(T):
 w=tuple(map(flip.get,v))
 P={v:Counter({0:1})}
 for _ in range(15):
  Q=defaultdict(Counter)
  for x,p in P.items():
   for y in T.get(x,()):
    nine=(x[0][1].count(9))
    for j,t in p.items():
     Q[y][j+nine]+=t

  P=Q
 for j,t in P.get(w,{}).items():
  by_seams[j]+=t
 @lru_cache(None)
 def avail(x,k,j):
  if j<0:return False
  if k==0:return x==w and j==0
  cost=x[0][1].count(9)
  return any(avail(y,k-1,j-cost) for y in T.get(x,()))
 def recover(x,k,j,acc):
  if k==0:
   assert x==w and j==0
   assert all(a in (7,9) for L,R,_ in acc for a in L+R)
   t=acc[0][2]
   assert all(s==t^(i%2) for i,(_,_,s) in enumerate(acc))
   changes=sum(L[s]==9 for L,R,s in acc)
   assert changes==(0 if count==0 else 1)
   low[count]+=1
   return
  cost=x[0][1].count(9)
  for y in T.get(x,()):
   if avail(y,k-1,j-cost):
    recover(y,k-1,j-cost,acc+[x[0]])
 for count in range(4):
  if avail(v,15,count):recover(v,15,count,[])
assert len(V)==96 and len(T)==90 and sum(map(len,T.values()))==178
assert dict(by_seams)=={0:2,2:30,4:360,5:600,6:3190,7:1980,8:4860,9:1440,10:1572,11:240}
assert dict(low)=={0:2,2:30}
print("96 events; 90 active event pairs; 178 transitions")
print("Schedules by 9-edge multiplicity:", sorted(by_seams.items()))
print("All schedules at multiplicity <=3 rigorously recovered and structurally checked:", sorted(low.items()))
