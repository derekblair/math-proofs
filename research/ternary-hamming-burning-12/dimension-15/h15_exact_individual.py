import numpy as np
from h15_slice import distribution
source=open('h15_hybrid.py').read().split('T=json.load')[0]
exec(source)
@cache
def aggregate_vec(n,k0,k1,k2,u):
    h=list(comps(n));M=[m for m in h if all(x<=y for x,y in zip(m,(k0,k1,k2)))]
    if u>n:return np.zeros(len(h),dtype=np.int64)
    return np.array([sum(sum(distribution(m,x)[max(0,u):]) for m in M) for x in h],dtype=np.int64)
def calc_exact(p,remaining):
 n=p[4];mx=[0]*8; reps=0
 shapes=[tuple(v for v in comps(p[i]) if i or not v[2]) for i in range(4)]
 for H in product(*shapes):
  A=(((0,0,0,0),1),)
  for i,h in enumerate(H):
   for letter,num in enumerate(h):
    T=tuple(tuple(int(s==v) for s in (*P[i],letter)) for v in range(3))
    for _ in range(num):A=step(A,T)
  reps+=1
  if not A:continue
  Y=[int(np.max(sum(v*aggregate_vec(n,4-i,5-j,6-k,u-l) for (i,j,k,l),v in A))) for u in range(8,16)]
  mx=list(map(max,mx,Y))
 return mx,remaining-sum(mx),reps
table=json.load(open('H15-HYBRID-SURVIVORS.json')); leftover=[]
for i,(p,x,_) in enumerate(table):
 b,remain,nn=calc_exact(p,x)
 print(i,p,x,b,'remain',remain,nn,flush=True)
 if remain<=0:leftover.append((p,x,b))
json.dump(leftover,open('H15-EXACT-INDIV-SURVIVORS.json','w'))
print('remaining',len(leftover),flush=True)
