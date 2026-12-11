from itertools import combinations,product
from collections import Counter
from random import Random
R=Random(25023)
def change(t):
 e,a,*r=t
 assert e==0
 return (0,a,*[(a-x)%3 for x in r])
def hist(a):
 return tuple(a.count(x) for x in range(3))
def sig(Rows):
 return sorted(sorted(hist([(t[i]-t[j])%3 for t in Rows])) for i,j in combinations(range(5),2))
def balanced(Rows,M):
 return all(len(set(hist([(M[i]-r[j])%3 for i,r in enumerate(Rows)])))==1 for j in range(5))
ct=0;yes=0
for n in (3,6):
 for k in range(180):
  X=[(0,*[R.randrange(3) for j in range(4)]) for i in range(n)]
  Y=[change(x) for x in X]
  assert sig(X)==sig(Y) and X==[change(y) for y in Y]
  for M in product(range(3),repeat=n):
   N=[(x[1]-m)%3 for x,m in zip(X,M)]
   out=balanced(X,M);assert out==balanced(Y,N)
   ct+=1;yes+=out
print('histogram_and_neutrality_checks',ct,'positive_controls',yes)
