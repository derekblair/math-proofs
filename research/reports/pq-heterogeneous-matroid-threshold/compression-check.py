from itertools import combinations,product
from random import Random
R=Random(4)
def score(f,N,C):
 M=sum(1<<i for i in C); d={}
 for z,val in enumerate(f):
  a=z&M; d[a]=max(d.get(a,val),val)
 return sum(d.values())
checks=0
for n in range(1,8):
 sets=[C for k in range(n+1) for C in combinations(range(n),k)]
 for i in range(n):
  for repetition in range(30):
   f=[R.randrange(-20,21) for _ in range(1<<n)]
   g=[(min if z>>i&1 else max)(f[z],f[z^(1<<i)]) for z in range(1<<n)]
   for C in sets:
    assert score(g,n,C)<=score(f,n,C)
    if i not in C: assert score(g,n,C)==score(f,n,C)
    checks+=1
print('exact integer compression checks',checks)
