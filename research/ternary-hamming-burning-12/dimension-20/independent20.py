from collections import defaultdict
from functools import lru_cache
from itertools import product
import numpy as np
import json
from slice import comps,distribution
P=((0,0,0),(0,0,1),(0,1,0),(0,1,1))
@lru_cache(4096)
def local(n,i,j,k,l):
 h=list(comps(n))
 m=[m for m in h if m[0]+i<=6 and m[1]+j<=7 and m[2]+k<=8]
 return np.fromiter((sum(sum(distribution(x,y)[max(0,10-l):]) for x in m) for y in h),dtype=np.int64)
def fourth(p):
 d=p[4]; best=0
 shapes=[tuple(v for v in comps(p[i]) if i or not v[2]) for i in range(4)]
 for H in product(*shapes):
  A={(0,0,0,0):1}
  for i,h in enumerate(H):
   for a,c in enumerate(h):
    for _ in range(c):
     B=defaultdict(int)
     for (u,v,w,l),mass in A.items():
      for z in range(3):
       up=u+(z==P[i][0]);vp=v+(z==P[i][1]);wp=w+(z==P[i][2])
       if up<=6 and vp<=7 and wp<=8:
        B[up,vp,wp,l+(z==a)]+=mass
     A=B
  if A: best=max(best,int(np.max(sum(mass*local(d,*s) for s,mass in A.items()))))
 return best
cpp={}
for line in open('H20-SCOUT.log'):
 a=line.split()
 if len(a)==12 and a[9:11]==['special','reps']:cpp[tuple(map(int,a[:5]))]=int(a[6])
rows=json.load(open('H20-TRIPLES.json'))
assert len(rows)==len(cpp)==52
for p,_ in rows:
 m=fourth(p)
 assert m==cpp[tuple(p)]
 print(*p,m,flush=True)
print('PASS all 52 fourth-centre maxima independently matched.')
