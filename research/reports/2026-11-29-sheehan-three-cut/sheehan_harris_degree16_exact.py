from fractions import Fraction as F
assert 45**16 < 240*32**16
assert 7**15 < 210*5**15
a,b,p=F(179,250),F(69,200),F(329,1000)
q=1-p
theta=b/a**2
assert 0 < theta < 1
assert 2*b<=a and b+b*b<=a*a and a*b+b*b<=a**3 and b<=a*a and b<=a
assert 0<p<=q*q and 2*a>=1
L0=15*a**15*theta**2
L1=30*b*a**14*theta
e0=q*(1+L1)/a
e1=p*(1+L0)/b
assert 0<e0<1 and 0<e1<1
assert q**15 + max(e0,e1)**8 < 1
assert 15*a**14<1
print("exact rational checks passed", *map(float,(L0,L1,e0,e1,q**15+max(e0,e1)**8,15*a**14)))
