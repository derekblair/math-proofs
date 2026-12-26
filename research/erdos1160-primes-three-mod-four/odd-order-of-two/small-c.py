from fractions import Fraction as F
# For integer a >= 256, k >= a-1 and r < .08 k,
# c=k-3r > .76k >= .76*255=193.8.
assert F(19,25)*255 > 193
c=194
# log2(x)/x decreases for x>=194; endpoint exact.
assert 2**c >= c**25
# BNV record term (2c+2)log2(c)+4c-1 < .11c^2.
assert F(2,25)+F(102,25*c) < F(11,100)
# Generic map spare 4c^(2/3) <= c^2/250.
assert c**4 >= 10**9
# Power + commutator + records + rare spare: 1.11c^2+25c.
assert F(111,100)+F(25,c) < F(5,4)
assert F(1114,1000)+F(1,2*6125)<F(5,4)
print("middle BNV small-c correction PASS", c, F(111,100)+F(25,c))
