"""Exact constants for the class-two-core reservoir join."""
from fractions import Fraction as F
def f(z):
    return F(2,27)*(1-z)**3+(1-z)*z*z/4+z**3/54
assert f(F(2,3))==F(11,243)
assert f(F(1,5))>F(11,243)
assert 80**8<=2**79 and 81**8<2*80**8
def C(k):
    return F(2,27)*(k-2)**3+k-2+F(4,27)
def Q(m):
    return F(2,27)*m**3-F(4,9)*m*m
def pN(x):
    a=x+80
    return Q(a+2)-5-C(a)-F(a*a,8)-F(a,2)
def pS(x):
    a=x+80
    k=a-1
    return Q(a+2)-5-C(k)-F(9*k*k,16)-F(5*k,2)-6
coeff=((F(48019,27),F(287,6),F(23,72)),(F(34583,144),F(821,72),F(5,48)))
for fn,cs in zip((pN,pS),coeff):
    assert all(c>0 for c in cs)
    for t in range(4):
        assert fn(t)==sum(c*t**i for i,c in enumerate(cs))
assert F(2025472,55296)>5
print("CLASS2-CORE-JOINT-TAIL-EXACT-PASS")
