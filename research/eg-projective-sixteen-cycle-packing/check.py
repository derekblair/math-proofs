from fractions import Fraction
from math import ceil

# Sharp constants in the counting argument.
layer = 4*6 - 2*4
assert layer == 16
assert 4 + layer + 5*layer == 100
for R in range(51):
    for b in range(R+1):
        for q in range(21):
            P = 6+R
            lost = (5*P+6*b+R)//2 + (9+R) + 21*q
            margin = 2*(P+b+lost)-2
            assert margin <= 58+18*R+42*q
            for d in (0,1,2,199,200,201):
                N = 58+18*R+42*q+d
                H = Fraction(N,2)+1-P-b
                assert ceil((H-lost)/100) >= ceil(Fraction(d,200))
print("PASS radius-two patch bound and exact packing coefficients")
