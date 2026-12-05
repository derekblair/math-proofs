from fractions import Fraction as F
from math import comb

def w(n,k,t):
    return sum((-1)**j*comb(n-k,j)*t**(k+j+1)/(k+j+1)
               for j in range(n-k+1))

def score(n,V,t):return sum(c*w(n,k,t) for k,c in enumerate(V))

min0=score(12,(1,12,30,39),F(1))
min1=score(11,(1,11,25,28),F(1,2))
bip=score(11,(1,10,20,20,10,2),F(1,2))
other=score(11,(1,10,24,19),F(1,2))
assert min0==F(579,2860)
assert min1==F(1756961,8110080)
assert bip==F(22957,114688)
assert 60*min(min0,min1,bip,other)>12 and other>bip
for n,val in [(10,19),(11,28),(12,39)]:
    assert F(comb(n,3))-F(n*(n-1)**2,8)>val-1
for ell in [5,7,9]:
    assert ell+(10-ell)*(ell//2)+(10-ell)**2//4<=21
print('PASS exact independent probability margins',min0,min1,bip,other)
