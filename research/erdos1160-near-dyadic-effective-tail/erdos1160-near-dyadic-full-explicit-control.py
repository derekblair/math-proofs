from fractions import Fraction as F
c=100000;mu=100
assert F(81,5000)-F(3,c)>=F(1,62)
assert 1+F(1001,1000)**2/2+F(1,2000)+F(7,2)*F(1001,1000)/c+F(6,c*c)<=F(151,100)
assert F(1,3000)+F(1,32*1000**2)<F(1,2900)
assert mu*(F(1,62)-F(1,2900))-F(151,100)>F(1,20)
assert (F(2,27)-F(369,5000)-F(1,2900000))*c-F(151,100)-F(1,c)>1
assert F(2,9)-F(1,9)-F(1,288)==F(31,288)
assert F(31,288000)-F(20,10**6)-F(4,10**18)>F(1,20000)
assert 3*2**99+21<2**101
print("FULL-NEAR-DYADIC-EXPLICIT-TAIL-ARITHMETIC-PASS")
