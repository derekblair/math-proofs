from itertools import chain,combinations
from exactfive import d,test,universe
from all125 import maxpairs
A=universe(25)
B=universe(31)
for cap in (25,28,30):
 C=tuple(y for y in B if y<=cap)
 compatible=lambda x,y:all(not d(x+y+j) for j in (6,8,9))
 M=set()
 hits={y:frozenset(x for x in A if compatible(x,y)) for y in C}
 for n in range(len(A)+1):
  for s in combinations(A,n):
   t=frozenset(s)
   Y=tuple(y for y in C if t<=hits[y])
   if not test(s,Y,25,31):continue
   X=tuple(x for x in A if all(x in hits[y] for y in Y))
   M.add((X,Y))
 v=set(maxpairs(A,C))
 assert M==v
 print('Raw 2^15 subset saturation agrees',cap,len(M),flush=True)
