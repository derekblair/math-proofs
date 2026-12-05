from fractions import Fraction as F
P=lambda t:4*t**4+4*t**3+t*t+3*t
rows=[]
for x in range(1,65):
    t=F((x**512-1).bit_length(),512)
    assert P(t)<97*x
    rows.append((P(t)/x,x))
assert max(rows)==(F(3324061816983,34359738368),46)
assert P(6)==6102<97*64
assert 6*F(2,3)==4
print("BNV-98-RATIONAL-SCALARS-PASS")
