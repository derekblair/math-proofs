from pathlib import Path
from itertools import accumulate
from collections import Counter
counts=Counter();h=Counter()
for l in Path('breaks.txt').read_text().splitlines():
 G=tuple(map(int,l))
 if G.count(6)!=1:continue
 mark=G.index(6);B=tuple(accumulate((0,)+G[:-1]))
 assert len({b%15 for b in B})==15
 pos={j:{t%15 for t in range(b,b+d+1)} for j,(b,d) in enumerate(zip(B,G))}
 I={i:j for j,(b,d) in enumerate(zip(B,G)) for i in range(b,b+d)}
 assert len(I)==30
 def w(i,s):return I[(i+15*s)%30]
 def c(i):return int(i%30 in B)
 for i in range(15):
  s=c(i)
  expect={j for j,S in pos.items() if S&{(i-1)%15,i,(i+1)%15}}
  slots=(w(i-1,s),w(i-1,1-s),w(i,1-s),w(i-2,1-c(i-1)),w(i+1,1-c(i+1)))
  assert len(expect)==len(set(slots))==5 and expect==set(slots)
  H=[]
  for j in slots:
   V={d for d in range(-6,9) if (d+i-1)%15 in pos[j]}
   assert len(V)==G[j]+1
   a,b=min(V),max(V)
   assert G[j]<=6
   # The selected face's representation stays a true interval around the anchors,
   # not a wrapped sector at either end of the 15-seat long coordinate window.
   assert b-a==G[j]
   if j!=mark:assert -5<=a<=b<=7
   H.append((a,b))
  assert H[3][1]==0 and H[4][0]==2
  assert (H[0][0]<=-1,H[0][1]>=3)==(s==c(i-1),s==c(i+1))
  counts['masked' if mark in slots else 'retained']+=1
 h[sum(mark in {j for j,S in pos.items() if S&{(i-1)%15,i,(i+1)%15}} for i in range(15))]+=1
assert sum(h.values())==108
print('single-gap-six geometries',sum(h.values()),'mask histogram',sorted(h.items()),'quintet audit',sorted(counts.items()))
