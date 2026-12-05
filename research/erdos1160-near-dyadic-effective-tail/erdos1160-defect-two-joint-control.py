from fractions import Fraction as F
def Q(m):return F(2,27)*m**3-F(4,9)*m*m
for b in range(288,294):
    assert Q(b+4)-4-(F(5,72)*b**3+2*b+3)==F(b**3+96*b*b-432*b-2024,216)
assert 288**3+96*288**2-432*288-2024>0
assert 3*288**2+192*288-432>0
assert 288*5>132
print("DEFECT-TWO-JOINT-TAIL-EXACT-PASS")
