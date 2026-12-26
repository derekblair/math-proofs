from fractions import Fraction as F
A=2**32
D=lambda r:r*(F(4,9)-F(20,9)*r+F(325,108)*r*r)
d=lambda r:F(4,9)-F(40,9)*r+F(325,36)*r*r
dd=lambda r:-F(40,9)+F(325,18)*r
assert dd(F(1,10))<0<d(F(1,10))
assert D(F(1,100))>F(21,5000)
assert 1600**3<=A and F(21,5000)-F(6,1600)==F(9,20000)
assert F(48,5)+F(9,2)/A+F(8,A*A)<10
# Dividing each margin by a^2 leaves a positive linear term
# minus nonnegative constants and inverse powers, hence increasing.
rows=[(F(9,20000),F(10),1,3),(F(2,27)-F(5,72),0,3,5),
      (F(2,27)-F(73,1000),0,1,3),(F(2,27)-F(281,4000),F(7,8),5,6)]
for h,q,l,c in rows:
    gap=h*A-q-F(l,A)-F(c,A*A)
    assert gap>1
    print("margin/a^2", gap)
assert A*A-2>A+1
assert 2**22>=16 and 4096**4==2**48
assert 32**4<=2**22 and 32**4*4<=2**22
assert F(3,100)<F(7,40)**2
assert F(231,3200)+F(53,200000)+F(2,2**44)+F(1,2**66)<F(73,1000)
assert F(28,2**22)+F(7,128)+F(2,2**44)+F(1,2**66)<F(73,1000)
assert F(5,4096)+F(10,2**22)<F(1,100)
assert F(2)+F(1,4)+F(1,400)+F(1,100)<F(23,10)
print("full analytic scalar controls PASS",A)
