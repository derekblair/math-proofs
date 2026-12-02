from geom import *
HIT=lambda d,m:any(d+m<=s<=d+2*m for s in (4,8,16,32))
D=[(d,m) for d in range(3,11) for m in range(d+1) if d+m<=10 and not HIT(d,m) and (d,m)!=(3,0)]
E={(a,b) for a,b in combinations(range(4),2)}
R=[(0,1,2),(0,2,3),(0,3,1),(1,2,3)]
K=Counter();A=Counter()
for t1,t2,t3 in product(D,repeat=3):
 T=((3,2),t1,t2,t3); ds=tuple(d for d,m in T)
 if min(ds[1:])<5:continue
 if any(d==10 for d in ds[1:]):continue # T2 has no ordinary edge
 if t1>t3:continue
 # central marks 0,1, leaving C[2] unmarked; neighbor 2 uses both marks
 G,F,C=patch(R,{(3,i):ds[a]-3 for i,a in enumerate(R[3])},{0,1,2},ds)
 f={C[0],C[1]}; q={C[2]}
 candidates=[v for v in range(len(G)) if v not in f|q]
 meta=[tuple(i for i in range(1,4) if v in F[i]) for v in candidates]
 need=[None,*[m-len(f&F[i]) for i,(d,m) in enumerate(T) if i]]
 if min(need[1:])<0:continue
 pools=[None,*[sum(i in x for x in meta) for i in range(1,4)]]
 CY=cycles(G)
 def go(i,M):
  if i==len(candidates):
   K['masks']+=1
   if any(not HIT(d,(b&M).bit_count()) for b,d in ()):raise Exception
   if any(HIT(d,(b&M).bit_count()) for b,d in CY):return
   A[T[1:]]+=1
   return
  fx=meta[i]
  for j in fx:pools[j]-=1
  if all(need[j]<=pools[j] for j in fx):go(i+1,M)
  if all(need[j]>0 for j in fx):
   for j in fx:need[j]-=1
   if all(need[j]<=pools[j] for j in fx):go(i+1,M|(1<<candidates[i]))
   for j in fx:need[j]+=1
  for j in fx:pools[j]+=1
 go(0,sum(1<<v for v in f))
print(K,sum(A.values()),len(A))
for t,n in sorted(A.items()):print(t,n)
assert K['masks']==2309 and not A
