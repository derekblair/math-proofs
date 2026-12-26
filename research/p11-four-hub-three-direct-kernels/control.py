from itertools import product
from collections import defaultdict
from fractions import Fraction as F
from math import prod
import random
R=random.Random(6510019)
def W(x,y,z):
 x,y,z=sorted((x,y,z),reverse=True)
 return x+y if z*(x+y)<=x*y else (x*y+x*z+y*z)**2/(4*x*y*z)
assert W(F('.65'),F('.65'),F('.52'))<F('1.48')
assert F('.35')+F(77,47)<F('1.99') and F('.6')+F(18,13)<F('1.99')
assert F(27,17)<F('.61')+F('.99')
print('rational square/rectangle charges certified')
def mat(n):return [[R.choice((-2,-1,0,0,1,2)) for _ in range(n)] for _ in range(n)]
def mm(A,B):return [[sum(a*b for a,b in zip(x,y)) for y in zip(*B)] for x in A]
def full(n,edges,k):
 return sum(prod(M[x[a]][x[b]] for a,b,M in edges) for x in product(range(n),repeat=k))
def classify(n,actual,missing):
 V=range(n)
 D={r:mat(n) for r in actual}
 Q={r:[mat(n),mat(n)] for r in missing}
 E=[(a,b,w) for (a,b),w in D.items()]
 for h,((a,b),(P,S)) in enumerate(Q.items(),4):E.extend([(a,h,P),(h,b,S)])
 ref=full(n,E,4+len(Q))
 W={r:mm(*q) for r,q in Q.items()}
 core=full(n,[(a,b,w) for (a,b),w in (D|W).items()],4)
 assert core==ref
 def check(a0, expected_remaining_cycle):
  rest=[i for i in range(4) if i!=a0];other=[i for i in range(4,4+len(Q))]
  vals=0
  all_edges=D|W
  for v in V:
   unaries={i:[1]*n for i in rest}
   fixed={}
   for (a,b),T in all_edges.items():
    if a==a0:
     for z in V:unaries[b][z]*=T[v][z]
    elif b==a0:
     for z in V:unaries[a][z]*=T[z][v]
    elif (a,b) in D:fixed[a,b]=T
    else:
     h=4+list(Q).index((a,b));P,S=Q[a,b];fixed[a,h]=P;fixed[h,b]=S
   active=set(x for r in fixed for x in r)
   assert len(active)==expected_remaining_cycle and all(sum(x in r for r in fixed)==2 for x in active)
   ids={j:i for i,j in enumerate(sorted(active))}
   vals+=sum(prod(T[x[ids[a]]][x[ids[b]]] for (a,b),T in fixed.items())*
             prod(w[x[ids[i]]] for i,w in unaries.items()) for x in product(V,repeat=len(ids)))
  assert vals==ref
 if actual==[(0,1),(1,2),(2,3)]:
  check(1,5);check(2,5)
 elif actual==[(0,1),(0,2),(0,3)]:
  check(0,6)
 else:
  for v in range(3):check(v,5)
  # Low core split aggregating a 3-mediator key on each side. Pattern
  # contains spokes (0,3),(1,3),(2,3) oriented toward apex 3.
  S,T=defaultdict(int),defaultdict(int)
  for a,b,c in product(V,repeat=3):
   h=prod(D[p][x][y] for p,x,y in [((0,1),a,b),((0,2),a,c),((1,2),b,c)])
   for key in product(V,repeat=3):S[key]+=h*prod(Q[i,3][0][x][k] for i,(x,k) in enumerate(zip((a,b,c),key)))
  for d in V:
   for key in product(V,repeat=3):T[key]+=prod(Q[i,3][1][k][d] for i,k in enumerate(key))
  assert sum(S[k]*T[k] for k in S)==ref
for i in range(60):
 n=2+i%2
 classify(n,[(0,1),(1,2),(2,3)],[(0,2),(0,3),(1,3)])
 classify(n,[(0,1),(0,2),(0,3)],[(1,2),(1,3),(2,3)])
 classify(n,[(0,1),(0,2),(1,2)],[(0,3),(1,3),(2,3)])
print('180 signed controls comparing literal unsuppressed graphs to path/triangle/star quotient routes')
