from fractions import Fraction as F
from heapq import heappush,heappop
for N in (4,7,12,32,64,100):
 e=F(1,32*N); V=N+1
 q=[(-F(1,2)+2*e*t,1+(-1)**t*e,0) for t in range(V)]
 q=[(x,y,-x-y) for x,y,_ in q]
 D=[[4+t*(1-2*e)+q[t][j] for t in range(V)] for j in range(3)]
 arcs=[(t,t+1,1) for t in range(N)]+[(V,0,D[0][0])]
 for j in (1,2):
  arcs += [(V+j,t,D[j][t]) for t in range(V)]
  arcs += [(V+j,V+2+j,N+10)]
 def dist(s):
  d={s:F(0)}; pq=[(F(0),s)]
  while pq:
   du,u=heappop(pq)
   if du!=d[u]: continue
   for a,b,w in arcs:
    if a==u and (b not in d or d[b]>du+w):
     d[b]=du+w;heappush(pq,(d[b],b))
  return d
 for j in range(3):
  d=dist(V+j)
  assert [d[t] for t in range(V)]==D[j]
 rad=[max(map(abs,p)) for p in q]
 assert set(rad)=={1-e,1+e}
 assert sum((u-1)*(v-1)<0 for u,v in zip(rad,rad[1:]))==N
 print(N,'exact true distance crossings')
