from fractions import Fraction as F
A=256
mark=F(1,8)+F(8,25)/16+F(1,64)+F(9,100)/64+F(3,8*A)+F(5,32*A)+(F(5,16)+F(7,A))/64
loss=F(9,50)*F(9,100)+F(13,4*A)+F(27,10)*F(9,100)/A+F(1,8*A)+F(3,8*A*A)
assert mark<F(9,50)<F(84,225)
assert loss<F(1,2)*F(8,25)**2
r0=F(3,2)*F(8,25)**2*A-12-F(31,A)
assert r0>0
assert F(1,2)*F(8,25)**2*A >=1+F(9,100)+F(7,A)
def Q(c):return c*c+F(3,8)*(1-c)**2+c*(1-c)/8
assert max(Q(0),Q(F(91,100)))<F(17,20)
assert max(Q(0),Q(F(19,25))+F(19,25)**2/8)<F(5,6)
assert F(3477320999,6912000000)>F(17,20)-F(5,6)
assert F(1,16)<F(1,6) and F(1,64)<F(1,36)
print("uniform q=1 mod8 analytic PASS",mark,loss,r0)
