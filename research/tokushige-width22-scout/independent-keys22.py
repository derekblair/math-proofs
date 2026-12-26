from pathlib import Path
from itertools import product,combinations_with_replacement
from collections import defaultdict
W=22
T=[p for p in product(range(11),repeat=3) if sum(p)==W and sum(i*p[i] for i in range(3))%3==0]
D=defaultdict(set);total=0
for a in T:
 for h in range(3):
  z=[a[(i+h)%3] for i in range(3)]
  if not(z[1]>=z[2]>=z[0]):continue
  p,q=z[1:];w=f'{p}x{q}'
  for j,g in product(T,repeat=2):
   G=tuple(g[(v-h)%3] for v in range(3));dg=[G[i]-j[i] for i in range(3)]
   K=[]
   for x,y in product(range(-p,q+1),repeat=2):
    h0,h1,h2=x,y,q-p-x-y
    if -p<=h2<=q and (h2-h0,h0-h1,h1-h2)==tuple(dg):
     K.append((h0,h1,h2))
   assert len(K)==1,(a,h,j,g,K)
   A=K[0];D[w].add(min(A,A[1:]+A[:1],A[2:]+A[:2])); total+=1
for w,Z in D.items():
 E={tuple(int(i) for line in h for i in line) for h in combinations_with_replacement(sorted(Z),3)}
 F={tuple(map(int,l.split())) for l in Path(f'KEYS22-no11-{w}.txt').read_text().splitlines()}
 assert len(E)==len(F) and E==F
print('exact independent bounded-coordinate solves',total,'ordered local widths',len(D),'canonical keys',sum(len(Path(f"KEYS22-no11-{w}.txt").read_text().splitlines()) for w in D))
