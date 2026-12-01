from geom import *
from five_regions import rows,e
from itertools import product,combinations
K=Counter()
for z,E,R in rows():
 forced={0}
 other=[i for i,w in enumerate(R) if i and len(w)==3]
 for bits in product((0,1),repeat=len(other)):
  fill=forced|{i for i,b in zip(other,bits) if b}
  ds=[6,8,9,9,9]
  seats=[[(i,j) for i,w in enumerate(R) if i not in fill for j,v in enumerate(w) if v==a] for a in range(5)]
  for P in product(*[list(compositions(ds[a]-sum(a in eg for eg in E),len(seats[a]))) for a in range(5)]):
   L={k:l for A,X in zip(seats,P) for k,l in zip(A,X)}
   G,F,C=patch(R,L,fill,ds)
   K['patch',z]+=1
   Cs=cycles(G)
   for Z in combinations(F[0],2):
    H=F[0]-set(Z)
    if any(len(H&F[j])!=1 for j in range(1,5)):continue
    for v in F[1]-set.union(*(F[j] for j in (0,2,3,4))):
     M=sum(1<<u for u in H|{v})
     K['mask',z]+=1
     if not any(target(d,(b&M).bit_count()) for b,d in Cs):
      K['survive',z]+=1
      if K['survive',z]<=3:print('BAD',R,sorted(fill),L,M)
print(K)
assert K['patch',0]==111 and K['mask',0]==5 and not K['survive',0]
assert K['patch',1]==3530 and K['mask',1]==6440 and not K['survive',1]
