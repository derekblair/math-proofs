from math import comb
from fractions import Fraction as F
def erasure(n,t,r):
 k=n-t;q=F(1,r);M=r*r
 fixed=(q+(1-q)/M)**k
 adaptive=sum(comb(n,j)*q**j*(1-q)**(n-j)*F(1,M)**max(0,k-j) for j in range(n+1))
 assert fixed<=adaptive<=min(1,comb(n,t)*fixed)
 return fixed,adaptive
for n in range(1,15):
 for t in range(n+1):
  for r in (2,3,10,100,1000):
   erasure(n,t,r)
for n,t,r in ((2,1,2),(2,1,10),(8,3,1000),(8,3,1000000)):
 f,a=erasure(n,t,r)
 print(n,t,r,'fixed',str(f) if r<50 else float(f),'adaptive',str(a) if r<50 else float(a),'ratio',float(a/f),'ceiling',comb(n,t))
# Joint transcript fixture, all 8^2 input tuples and 2^2 erasure flags.
from itertools import product
C={}
for a,b,u,v,e,f in product(range(4),range(4),range(2),range(2),range(2),range(2)):
    i=0 if not e or f else 1
    view=(u^v,a if e else -1,b if f else -1,i, (a,u) if i==0 else (b,v))
    C.setdefault(view,{}).setdefault((a,b,u,v),0)
    C[view][(a,b,u,v)]+=1
joint=F(sum(max(c.values()) for c in C.values()),256)
assert joint==F(13,16)
print("joint XOR fixture",joint)
