from geom import cycles,target
from glue_native import _hit,ctypes
from random import Random
rng=Random(19)
count=0
for _ in range(300):
 n=rng.randint(3,30);G=[set() for i in range(n)]
 def add(a,b):G[a].add(b);G[b].add(a)
 for i in range(n):add(i,(i+1)%n)
 edges=[(i,j) for i in range(n) for j in range(i+1,n) if j not in G[i]]
 rng.shuffle(edges)
 for i,j in edges[:n]:
  if len(G[i])<3 and len(G[j])<3:add(i,j)
 C=cycles(G);A=(ctypes.c_uint64*n)(*(sum(1<<i for i in g) for g in G))
 for _ in range(15):
  m=rng.getrandbits(n)
  assert bool(_hit(n,A,m))==any(target(d,(M&m).bit_count()) for M,d in C)
  count+=1
assert count==4500
print('Exact native / independent Python control: 4500 masks',flush=True)
