from random import Random
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import prod
rng=Random(4846); cases=0
for k in (4,6):
 for _ in range(600):
  n=[rng.randint(1,5) for _ in range(k)]
  E=[{(x,y):rng.randrange(-4,5) for x in range(n[i]) for y in range(n[(i+1)%k]) if rng.randrange(3)}
     for i in range(k)]
  @lru_cache(None)
  def plan(i,l):
   if l==1:return E[i]
   s=cuts[i,l];j=(i+s)%k;z=(i+l)%k
   out=defaultdict(int)
   for (a,b),v in plan(i,s).items():
    for c in range(n[z]):
     out[a,c]+=v*plan(j,l-s).get((b,c),0)
   return out
  cuts={(i,l):rng.randrange(1,l) for i in range(k) for l in range(2,k)}
  d=sum(prod(E[i].get((x[i],x[(i+1)%k]),0) for i in range(k))
        for x in product(*(range(ni) for ni in n)))
  for i in range(k):
   for s in range(1,k):
    y=sum(v*plan((i+s)%k,k-s).get((b,a),0) for (a,b),v in plan(i,s).items())
    assert y==d;cases+=1
print(cases,'signed layered cut/path-plan equivalences PASS')
