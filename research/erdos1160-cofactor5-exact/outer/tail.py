from fractions import Fraction as F
A=256
# Fixed boundary d/a=8/25, m/a<=9/100, m>=4, with beta+2<=m²/8.
mark=F(1,4)+F(8,25)/8+F(9,100)/32+F(1,2*A)+F(1,8*A)+F(5,256)+F(7,16*A)
assert mark<F(8,25)<F(84,225)
loss=F(8,25)*F(9,100)+F(7,2*A)+F(13,4)*F(9,100)/A+F(1,4*A)+F(3,4*A*A)
assert loss<F(1,2)*F(8,25)**2
r0=F(1,2)*F(8,25)**2*A-F(166,25)-1-F(15,A)
assert r0>0
assert F(8,25)*A>=7
assert F(1,2)*F(8,25)**2*A>=1+F(9,100)+F(5,A)
def rawq(c): return F(7,8)*c*c + F(7,16)*(1-c)**2+F(1,4)*c*(1-c)
def relq(c): return rawq(c)-c*c/8
assert max(rawq(0),rawq(F(19,25)))<F(5,6)
assert max(relq(0),relq(F(91,100)))<F(5,6)
cubic=F(1,8*13**3)+F(1,8*13)+F(1,32)
assert cubic<F(21,500)
far=(F(2,27)-F(21,500))*A+F(2,9)-F(7,8)-F(5,3*A)-F(6,A*A)-F(4,A)
assert far>0
print("q5 analytic tail PASS",mark,loss,r0,far)
