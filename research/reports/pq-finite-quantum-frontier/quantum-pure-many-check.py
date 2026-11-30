from fractions import Fraction as F
from math import comb
def cdf(n,q,h):
 return sum((F(comb(n,j))*q**j*(1-q)**(n-j) for j in range(min(h,n)+1)),F(0))
N=0
for n in range(1,15):
 for t in range(n+1):
  for den in (2,10,41):
   for num in range((den+1)//2,den+1):
    p=F(num,den); m=n-t
    H=[cdf(n,1-p,h) for h in range(n+1)]
    K=[cdf(m,F(1,2),h) for h in range(n+1)]
    assert all(H[h]>=(K[h-t] if h>=t else 0) for h in range(n+1))
    assert all(a<=b for a,b in zip(H,K))==(p**n<=F(1,2)**m)
    N+=1
print('exact rational quantile criterion, fixtures:',N)
