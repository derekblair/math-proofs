"""Independent finite projective-plane shape and integer profile controls."""
from itertools import product,combinations
from collections import Counter
P=[v for v in product(range(3),repeat=3)if next((x for x in v if x),0)==1]
Q=[{i for i,v in enumerate(P)if sum(a*b for a,b in zip(v,u))%3==0}for u in P]
assert len(Q)==13 and all(len(q)==4 for q in Q)
assert all(sum(i in q and j in q for q in Q)==1 for i,j in combinations(range(13),2))
for n,E in ((2,{(6,6,1,0,0):78}),(3,{(3,9,0,1,0):52,(4,6,3,0,0):234}),
            (4,{(0,12,0,0,1):13,(2,7,3,1,0):468,(3,4,6,0,0):234}),
            (5,{(1,6,4,2,0):702,(2,3,7,1,0):468,(0,8,4,0,1):117})):
 H=Counter()
 for Z in combinations(Q,n):
  r=[sum(p in l for l in Z)for p in range(13)]
  prof=tuple(r.count(i)for i in range(5));H[prof]+=1
  if n==5 and prof==(0,8,4,0,1):
   assert sorted(sum(r[i]==2 for i in l)for l in Z)==[1]*4+[4]
   assert all(sum(r[i]==2 for i in l)==1 for l in Q if l not in Z)
 assert H==E,(n,H,E)
 print(n,'unmatched:',dict(sorted(H.items())))
for n,P in ((10,[(1,0,0,12,0),(0,1,3,7,2),(0,0,6,4,3)]),
            (9,[(0,2,4,6,1),(0,1,7,3,2),(1,0,4,8,0)])):
 O={}
 for v in product(range(n+1),repeat=3):
  if sum(v)!=n:continue
  T=[sum(x*p[j]for x,p in zip(v,P))for j in range(5)]
  if any(t%(j+1)for j,t in enumerate(T)):continue
  s=[t//(j+1)for j,t in enumerate(T)]
  O[v]=(40-sum(s),*s)
 assert O==({(10,0,0):(0,10,0,0,30,0),(5,0,5):(2,5,0,10,20,3),(0,0,10):(4,0,0,20,10,6),(2,4,4):(3,2,2,12,17,4)}
 if n==10 else {(0,0,9):(1,9,0,12,18,0),(1,2,6):(2,6,2,14,15,1),(2,4,3):(3,3,4,16,12,2),(3,6,0):(4,0,6,18,9,3)})
 print(n,'subplanes:',dict(sorted(O.items())))
