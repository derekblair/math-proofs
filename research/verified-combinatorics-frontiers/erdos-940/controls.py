"""Exact finite tests of the written estimates and small-prime lifting argument."""
from itertools import combinations
from random import Random
R=Random(7363048)
def primes(n):
 return [p for p in range(2,n+1) if all(p%d for d in range(2,int(p**.5)+1))]
def conv(a,b,p):
 res=[0]*p
 for i,e in enumerate(a):
  if e:
   for j,f in enumerate(b):
    if f:res[(i+j)%p]+=e*f
 return res
C=0
for r in range(3,9):
 for p in primes(71):
  for gap in (0,1):
   for t in range(3):
    ds=[R.randrange(1,p) for _ in range(r-gap)]+[0]*gap
    p0=[1]+[0]*(p-1)
    for d in ds:
     y=[0]*p
     for x in range(p):y[d*pow(x,r,p)%p]+=1
     p0=conv(p0,y,p)
    assert sum(p0)==p**r
    s=r-gap
    for a,v in enumerate(p0):
     assert (v-p**(r-1))**2 <= (r-1)**(2*s)*p**(2*gap+s-int(a!=0))
     C+=1
J=0
for p in (2,3,5,7,11):
 for r in range(3,13):
  e=0;t=r
  while t%p==0:e+=1;t//=p
  k=2*e+1
  Z=p**3
  for u in range(1,p):
   values=[]
   for y in range(Z):
    a=u*(pow(1+p**(e+1)*y,r)-1)
    assert a%p**k==0
    values.append(a//p**k % Z)
   assert len(set(values))==Z
   J+=len(values)
print('exact local counts checked',C,'small-prime lifting residues',J)
