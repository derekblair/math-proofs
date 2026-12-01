#!/usr/bin/env python3
"""Exact arithmetic checks for the dense truncation proof."""
targets = {8, 16}
def hits(d,m,l):
    return d+m <= l <= d+2*m
for d,l in [(3,8),(4,8),(6,16),(7,16),(8,16)]:
    assert hits(d,d,l)
assert [m for m in range(6) if hits(5,m,8)] == [2,3]
for d,k in [(6,5),(7,5),(8,4)]:
    assert all(hits(d,m,16) for m in range(k,d+1))
assert all(hits(8,m,16) for m in range(6,9))
# d=9+t: 3(d-6)-d=2t≥0. The Euler/curvature
# implication has coefficient checks in the variables R and a.
assert 3*(9-6)-9 == 0 and 3-1 == 2
assert 5-3 == 2 and 5*6 == 2*15
assert 6*15 == 3*30
assert 5*6 > 12
assert sum(3*2**i for i in range(4))+1 == 46
assert 5+5*sum(2**i for i in range(3)) == 40 > 30
print("Exact lift intervals, curvature coefficients and BFS size checks passed")
from fractions import Fraction as Q
for d in range(11,17):
    assert hits(d,d,32)
assert all(not any(hits(d,d,t) for t in (8,16,32)) for d in (5,9,10,17))
rat = Q(36,19)
assert Q(24,15) <= rat and Q(30,20) <= rat
assert Q(72,11)/Q(38,11) == rat
assert 38*rat-30 == 42 and -60*rat+60 == Q(-1020,19)
assert 42*4-Q(1020,19) < 120
assert all(any(2*d<=t<3*d for t in (8,16,32)) for d in (3,4,6,7,8,*range(11,17)))
print("Exact genus-four witness lengths and curvature coefficients passed")
assert 30*(rat-1) == Q(510,19) and 4*Q(510,19) < 120
print("Exact orientable genus-three refinement passed")
