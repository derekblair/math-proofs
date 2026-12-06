"""Exact rational thresholds for explicit (not whole) near-dyadic tail coverage."""
from fractions import Fraction as F
from itertools import product
def crude(r):return (1-2*r)**3/8+(1-2*r)*r*r+r**3/4
def psd(r):return (1-2*r)**3/8+3*(1-2*r)*r*r/4+r**3/4
assert psd(F(1,10))==F(281,4000)
assert crude(F(1,3))==F(11,216)<psd(F(1,10))
assert F(2,27)-F(281,4000)==F(413,108000)
a=240
assert F(413,108000)*a**3 > F(7,8)*a*a+5*a+8
print("LINEAR",a,F(281,4000),F(413,108000)*a**3-(F(7,8)*a*a+5*a+8))
seen=0
for s,t,x,y in product(range(17),repeat=4):
 k=s+x+2*t+2*y;r=t+y;u=s+x
 if not k:continue
 E=x*(s*(s+1)//2+t*t)+2*y*(s*t+t*(t+1)//2)+s*x*(x-1)//2+(s+t)*y*(y-1)+2*t*x*y
 E3=F(s*x*u,2)+r*r*u-x*y*y-s*t*t+t*y*r
 assert E==E3-s*y
 if 10*r>=k:assert E3<=F(281,4000)*k**3
 seen+=1
print("RAW-FORMULA-ROWS",seen)

