from arcs import port
from itertools import product
Q=(port[0,1],port[1,2],port[0,2])
R=[]
for A in product(*(sorted(x) for x in Q)):
 if all(sum(A)-a in q for a,q in zip(A,Q)):R.append(A)
assert R==[(1,1,4),(1,1,10),(1,1,15)]
print('hypothetical dominated boundary triples',R,'perimeters',list(map(sum,R)))
for T in (32,64,128,256):
 D={4,8,16,32,64,128,256}&set(range(T+1))
 for k in range(0,T//2+1):
  a=T-2-k
  assert a>0
  for X in Q:
   assert {a+x+2 for x in X}&D==({T} if k in X else set())
 print('ceiling',T,'arithmetic domination implies spectral inclusion for orders ≤',T//2+1)
