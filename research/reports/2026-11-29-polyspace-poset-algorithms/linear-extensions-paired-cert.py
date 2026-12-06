from fractions import Fraction as F
from math import lcm
c=F(24749,10000); m=F(8,37); r=F(239,3000)-F(4,25)*m
def check(terms,target):
 e=lcm(*(z.denominator for _,z in terms))
 x=y=1
 for b,z in terms:
  k=int(e*z)
  f=b**k
  x*=f.numerator;y*=f.denominator
 assert x*target.denominator**e < y*target.numerator**e
 print(e)
check([(F(2),F(1)),(F(8,3),m)],c)
check([(F(2),1+4*r),(F(3,2),m)],c)
check([(F(5,2),F(1)),(F(24,25),m),(F(35,36),r)],c)
assert F(3,2)**25 < 2**16
assert F(24,25)**25 * F(36,35)**4 < 1
