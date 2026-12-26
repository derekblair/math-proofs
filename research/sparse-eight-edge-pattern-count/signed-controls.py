from itertools import product,permutations
from math import factorial
from random import Random

# Direct distinct-label injection vs partition Möbius inversion on mixed
# signed, disconnected or role-asymmetric cases. This is not FMM execution.
P=[
 ("matching3",6,[(0,1),(2,3),(4,5)]),
 ("triangle_bridge",5,[(0,1),(0,2),(1,2),(3,4)]),
 ("two_triangles",6,[(0,1),(0,2),(1,2),(3,4),(3,5),(4,5)]),
 ("diamond_with_isolate",5,[(0,1),(0,2),(1,2),(1,3),(2,3)]),
 ("two_blocks_at_cut",6,[(0,1),(0,2),(1,2),(2,3),(2,4),(2,5),(3,4),(4,5)]),
 ("degree2_not_a_path",6,[(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,5),(4,5)]),
]
def partitions(k,p=()):
 if len(p)==k:
  yield p
 else:
  for i in range(max(p,default=-1)+2):yield from partitions(k,p+(i,))
def direct(E,A,t,k):
 v=0
 for x in permutations(range(t),k):
  d=1
  for (i,j),F in zip(E,A):d*=F[x[i]][x[j]]
  v+=d
 return v
def inversion(E,A,t,k):
 v=0
 for p in partitions(k):
  if any(p[i]==p[j] for i,j in E):continue
  s=max(p)+1
  c=(-1)**(k-s)
  for i in range(s):c*=factorial(p.count(i)-1)
  b=0
  for x in product(range(t),repeat=s):
   d=1
   for (i,j),F in zip(E,A):d*=F[x[p[i]]][x[p[j]]]
   b+=d
  v+=c*b
 return v
r=Random(149261)
for name,k,E in P:
 values=[]
 for j in range(6):
  # Include a target smaller than the pattern (injective total forced zero).
  n=k-(j==0)
  mats=[[[0 if x==y else r.choice([0,-2,-1,1,3]) for y in range(n)] for x in range(n)] for _ in E]
  u=direct(E,mats,n,k);v=inversion(E,mats,n,k)
  assert u==v,(name,j,u,v)
  values.append(u)
 print(name,values)
print('SIGNED-PARTITION-CONTROLS-PASS',len(P)*6)
