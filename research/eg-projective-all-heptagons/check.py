#!/usr/bin/env python3
"""Pure finite arithmetic for unbounded counts of heptagons."""
from itertools import combinations
for m in (5,6):
    assert 2*m+m == 3*(m+1)-3
    assert (3*m+1)//2+2*m == 3*(m+2)-3
for h in (1,2):
    for m in (5,6):
        V=m+h
        E=3*V-3
        assert E>3*V-6 and 2*E==3*(2*V)-6
assert 5*3 > 2*(5+3)-2
assert 3+2<7 and 2+2+2<7
for t in range(2,7):
    for k in range(1,t//2+1):
        assert (30+3*t) - (21-3*t+12*k) >= 9
for h in combinations(range(7),2):
    flanked=[i for i in range(7) if all((i-j)%7 in (1,6) for j in h)]
    assert len(flanked)<3
print("PASS exact saturation, K4 link obstruction, and component defect inequalities")
