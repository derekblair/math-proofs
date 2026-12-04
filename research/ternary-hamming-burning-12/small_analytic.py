from fractions import Fraction as F
from itertools import product
from math import factorial,comb
P=[(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2)]
s=[(0,0,0,0,12),(0,0,0,1,11),(0,0,0,2,10),(0,0,0,3,9),(0,0,1,0,11),(0,0,1,1,10),(0,0,2,0,10),(0,1,0,0,11),(0,1,0,1,10)]
def compositions(n):return [(a,b,n-a-b) for a in range(n+1) for b in range(n-a+1)]
def score(prof):
 n=prof[4];types=[P[j] for j in range(4) for _ in range(prof[j])]
 worst=F(10**9)
 for c in product(range(3),repeat=len(types)):
  lower=F(0)
  for w in product(range(3),repeat=len(types)):
   budget=[b-sum(x==t[i] for x,t in zip(w,types)) for i,b in enumerate((3,4,5))]
   u=7-sum(x==y for x,y in zip(w,c))
   for m in compositions(n):
    if any(a>b for a,b in zip(m,budget)):continue
    size=factorial(n)//(factorial(m[0])*factorial(m[1])*factorial(m[2]))
    gap=u-max(m); V=F(n*n,4*(n-1))
    if gap>0:lower+=size*gap*gap/(V+gap*gap)
  worst=min(worst,lower)
 return worst
for x in s:
 f=score(x);assert f>12333;print(x,float(f),f,flush=True)
