from fractions import Fraction as F
A=256
# For a>=256, 2^ceilLog2(a+1) and a do not enter here except
# ceilLog2(a+1)<=a/16+1 (verify at each power-of-two jump).
mark=F(1,15)+F(1,10)+(F(1,10)+F(1,100))*F(8,25)+F(9,100)/40+F(9,20)/A+F(7,5)/(10*A)+(F(5,16)+F(6,A))/100
assert mark<F(11,50)<F(84,25)/9
loss=F(11,50)*F(9,100)+F(3,A)+F(57,25)*F(9,100)/A+F(1,10*A)+F(3,10*A*A)
assert loss<F(1,2)*F(8,25)**2
# Quadratic comparison after allocating c^2 flag cost in both branches.
# Coefficient in (c,m), with c+m<=a. On edge c+m=a both
# coefficient differences are convex; check endpoints.
raw=(F(5,8),F(3,10),F(1,10))
rel=(F(1,2),F(3,10),F(1,10))
for x,y,z in (raw,rel):
 assert x+y-z>=0 and max(x,y)<=F(5,6)
assert F(1,10)<=F(1,6) and F(1,40)<=F(1,36)
print("uniform e>=5 tail domination PASS",mark,loss)
