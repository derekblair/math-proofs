from math import comb
from functools import cache
from itertools import product
from collections import defaultdict
from h15_slice import comps, maxprofile
import json,time
P=((0,0,0),(0,0,1),(0,1,0),(0,1,1))
@cache
def aggregate(n,k0,k1,k2,u):
 return sum(maxprofile(m)[0][max(0,u)] for m in comps(n) if all(x<=y for x,y in zip(m,(k0,k1,k2))) and u<=n)
@cache
def step(A,T):
 b=defaultdict(int)
 for (i,j,k,l),v in A:
  for x,y,z,w in T:
   if i+x<=4 and j+y<=5 and k+z<=6:
    b[i+x,j+y,k+z,l+w]+=v
 return tuple(b.items())
def calc(p,remaining):
 n=p[4];mx=[0]*3; reps=0
 shapes=[tuple(v for v in comps(p[i]) if i or not v[2]) for i in range(4)]
 for H in product(*shapes):
  A=(((0,0,0,0),1),)
  for i,h in enumerate(H):
   for letter,num in enumerate(h):
    T=tuple(tuple(int(s==v) for s in (*P[i],letter)) for v in range(3))
    for _ in range(num):A=step(A,T)
  reps+=1
  Y=[sum(v*aggregate(n,4-i,5-j,6-k,u-l) for (i,j,k,l),v in A) for u in (8,9,10)]
  mx=list(map(max,mx,Y))
 bad2=remaining-mx[0]-mx[1]<=152532
 bad3=remaining-sum(mx)<=30505
 return mx,bad2,bad3,reps
T=json.load(open('H15-TRIPLES.json'))
left=[]
for i,(p,x) in enumerate(T):
 b,r2,r3,nn=calc(p,x)
 print(i,p,x,b,'fail2',r2,'fail3',r3,nn,flush=True)
 if r3:left.append((p,x,b))
json.dump(left,open('H15-HYBRID-SURVIVORS.json','w'))
print('survivors',len(left),flush=True)
