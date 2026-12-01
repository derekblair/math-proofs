from pathlib import Path
from collections import Counter
from itertools import accumulate,product,combinations
from pair import solve
import sys
patterns={tuple(11 if x=="Y" else (10 if x=="X" else int(x)) for x in w):int(m) for w,a,b,c,m in map(str.split,Path('REPLAY.log').read_text().splitlines()) if int(m)}
sizes=(5,6,7,9,10,11)
domains={1:sizes,2:(6,7,9,10,11),3:(6,9,10,11),4:(10,11),5:(10,)}
mode=[tuple(w for w,m in patterns.items() if m>>i&1) for i in range(4)]
def setup(G,wild=frozenset()):
 B=tuple(accumulate((0,)+G[:-1]))
 incoming=tuple(next(j for j,(a,g) in enumerate(zip(B,G)) if (i-a)%30<g) for i in range(30))
 def e(i,s):return incoming[(i+s*15)%30]
 def s(i):return int(i%30 in B)
 trs=[]
 for i in range(15):
  si=s(i)
  J=(e(i-1,si),e(i-1,1-si),e(i,1-si),e(i-2,1-s(i-1)),e(i+1,1-s(i+1)))
  m=(s(i-1)==si)+2*(s(i+1)==si)
  assert len(set(J))==5
  if wild.intersection(J):continue
  tbl=tuple(w for w in mode[m] if all(w[k] in domains[G[j]] for k,j in enumerate(J)))
  if not tbl:return None
  trs.append((J,tbl))
 for i,j in combinations(range(15),2):
  if i in wild or j in wild:continue
  r,q=G[i],G[j];d=(B[j]-B[i])%15
  tbl=tuple((f,h) for f,h in product(domains[r],domains[q]) if solve(r,f,d,q,h) is not None)
  if not tbl:return None
  trs.append(((i,j),tbl))
 return B,trs
