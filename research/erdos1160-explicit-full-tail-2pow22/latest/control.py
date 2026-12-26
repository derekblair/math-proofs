from fractions import Fraction as F
A=2**22
assert F(3,5)**8<F(13,50)**3
assert F(1,4)**2*F(3,4)**6<F(1,4)**3
assert F(13,50)+F(121,288)<F(7,10)
assert F(2,3)<F(7,10)
assert F(4,5)*A-1>=6**6
assert 160**3<=A and F(1,200)-F(7,1600)==F(1,1600)
assert F(53,5)+F(9,2)/A+F(8,A*A)<11
rows=[(F(1,1600),11,1,3),(F(2,27)-F(5,72),0,3,5),
      (F(2,27)-F(37,500),0,1,3),(F(2,27)-F(281,4000),F(7,8),5,6)]
for h,q,l,c in rows:
    gap=h*A-q-F(l,A)-F(c,A*A)
    assert gap>1
    print("margin/a^2",gap)
assert A*A-2>A+1
print("improved explicit cutoff controls PASS",A)
