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
a=1<<14
assert a**3>=32**8 and a**3>=(9*1024)**2 and a*a>=2*1024
assert F(33,512)*a**3+2 <= F(9,125)*a**3
assert F(5,72)*a**3+2*a+4 <= F(9,125)*a**3
assert F(281,4000)*a**3+F(7,8)*a*a+4*a+5 <= F(9,125)*a**3
assert (F(2,27)-F(9,125))*a**3>2*a+3
assert (32*a-9*(a-2)-23)>=a
assert (2*a+1)**2>=9*32*a
print("SUBLINEAR-PLUS-HIGH",a,F(33,512),F(9,125))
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

a=326
assert 10*a <= 4*(F(73,1000)*a+5)**2
assert F(73,1000)*a**3+21*a+92+3 <= F(147,2000)*a**3
assert F(281,4000)*a**3+F(7,8)*a*a+4*a+6 <= F(147,2000)*a**3
assert F(5,72)*a**3+2*a+5 <= F(147,2000)*a**3
assert (F(2,27)-F(147,2000))*a**3>a+6
assert (2*a+1)**2>=90*a
print("FIXED-R2-R3",a,F(73,1000),F(147,2000))
a=1024
assert 30*a <= 4*(F(71,1000)*a+15)**2
assert F(71,1000)*a**3+66*a+5282+3 <= F(147,2000)*a**3
assert 100*a-103>65*a+5284
assert (2*a+1)**2>=270*a
print("FIXED-PLUS-R4",a,F(71,1000),F(147,2000))
