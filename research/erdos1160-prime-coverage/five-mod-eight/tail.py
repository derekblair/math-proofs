from fractions import Fraction as F
A=256
mark=F(1,12)+(F(1,24)+F(1,72))*F(8,25)+F(9,100)/96+F(1,3*A)+F(7,72*A)+(F(5,16)+F(7,A))/144
assert mark<F(3,25)<F(84,225)
loss=F(3,25)*F(9,100)+F(8,3*A)+F(18,100*A)+F(1,12*A)+F(3,12*A*A)
assert loss<F(1,2)*F(8,25)**2
def q(c):
 return F(3,4)*c*c+F(5,16)*(1-c)**2+c*(1-c)/12
assert max(q(0),q(F(91,100)))<F(5,6)
assert max(q(0),q(F(19,25))+F(19,25)**2/8)<F(5,6)
assert F(1,24)<F(1,6) and F(1,96)<F(1,36)
print("uniform q=5 mod8 analytic PASS",mark,loss)
