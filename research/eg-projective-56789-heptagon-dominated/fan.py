from geom import patch
from glue import extend
from collections import Counter,defaultdict
from motifs import motifs
D={'B':(7,0),'P':(5,0),'H':(6,0),'Q':(5,1)}
def test(w):
 assert len(w)<=9 and all(D[x][1]==0 for x in w[:2])
 degrees=(9,D[w[1]][0],D[w[0]][0])
 R=[(0,1,2),(0,1,2)]
 G,F,C=patch(R,{(1,j):d-2 for j,d in enumerate(degrees)},{0},degrees)
 counts=defaultdict(Counter);survivors=0
 def walk(G,F,M,last,prev,i):
  nonlocal survivors
  if i==len(w):survivors+=1;return
  p,=(F[0]&F[last])-F[prev]
  if any(p in S for v,S in F.items() if v not in (0,last)):return
  nxt=len(F)
  def step(G,F,M,E):walk(G,F,M,nxt,last,i+1)
  extend(G,F,M,*D[w[i]],(0,last),tuple(v for v in F if v not in (0,last)),p,counts[i],step)
 walk(G,F,0,1,2,2)
 return counts,survivors
for w,target in motifs:
 rows,S=test(w)
 print(w,[(i,D[w[i]],r['extension','tested'],r['extension','survive']) for i,r in sorted(rows.items())])
 assert S==0 and rows[max(rows)]['extension','tested']==target
 assert rows[max(rows)]['extension','survive']==0
