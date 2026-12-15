from itertools import product
from collections import Counter
from functools import cache
from math import factorial,comb
def comps(n):
 for a in range(n+1):
  for b in range(n-a+1):yield a,b,n-a-b
@cache
def mult(c):
 v=factorial(sum(c))
 for x in c:v//=factorial(x)
 return v
@cache
def distribution(m,h):
 n=sum(m)
 a=[0]*(n+1)
 for A in comps(h[0]):
  if any(x>y for x,y in zip(A,m)):continue
  remain=tuple(y-x for x,y in zip(A,m))
  for B in comps(h[1]):
   if any(x>y for x,y in zip(B,remain)):continue
   C=tuple(y-x for x,y in zip(B,remain))
   a[A[0]+B[1]+C[2]]+=mult(A)*mult(B)*mult(C)
 assert sum(a)==mult(m)
 return a
@cache
def maxprofile(m):
 n=sum(m);out=[0]*(n+2);at=[None]*(n+2)
 for h in comps(n):
  a=distribution(m,h);v=0
  for i in range(n,-1,-1):
   v+=a[i]
   if v>out[i]:out[i]=v;at[i]=h
 return out,at
if __name__=='__main__':
 m=(4,5,6);N=mult(m)
 a,at=maxprofile(m)
 tails=[sum(sum(comb(15,j)*2**j for j in range(i+1)) for i in range(k+1)) for k in range(8)]
 print('radii 7..0',[(r,a[15-r],at[15-r]) for r in range(7,-1,-1)])
 for k in range(7,0,-1):print('after all radii >=',k,'residue bound',N-sum(a[15-r] for r in range(7,k-1,-1)),'tail radius<',k,tails[k-1])
