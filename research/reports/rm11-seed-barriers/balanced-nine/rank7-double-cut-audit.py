from itertools import combinations
from random import Random
r=Random(51318)
for _ in range(5000):
 w=sorted(r.choices(range(5),k=r.randrange(9)));s=len(w);p=r.randrange(s+1);n=r.randrange(s-p+1)
 u=[]
 for P in combinations(range(s),p):
  for N in combinations(set(range(s))-set(P),n):
   u.append(sum(w[x] for x in P)-sum(w[x] for x in N))
 assert min(u)==sum(w[:p])-sum(w[s-n:])
 assert max(u)==sum(w[s-p:])-sum(w[:n])
# Every weighting above is linear in the two Walsh character signs.
# Check the half-sum and half-difference coefficients independently.
for x in (-1,1):
 for y in (-1,1):
  for s in (-1,1):
   z=(x+s*y)//2
   assert z in (-1,0,1)
   assert (z==1)==(x==1 and s*y==1)
   assert (z==-1)==(x==-1 and s*y==-1)
print('VERIFIED 5,000 bin assignments by explicit enumeration; all eight cut-coefficient cases')
