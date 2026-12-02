#!/usr/bin/env python3
"""Small exact checks for the two-heptagon extension."""
from itertools import product

def direct(a,b):
    return any(x+y+2==8 for u,v in zip(a,b)
               for x in (u,sum(a)-u) for y in (v,sum(b)-v))

n=0
for a in product(range(1,4), repeat=3):
    if sum(a)!=6:
        continue
    b=tuple(d-2-r for d,r in zip((7,6,6),a))
    assert sum(b)==7 and min(b)>0
    assert direct(a,b)
    n+=1
assert n==7
for i in (3,4):
    a=i-1
    b=7-i-1
    assert sorted((a,b))==[2,3] and min(a,b)+7-max(a,b)+2==8
assert {1,2,5,6}|{3,4}|{0}==set(range(7))
assert 7+7+6-4==16 and 7+5*3-6==16 and 7+6+6+5-8==16
assert 3*(9+8//3)<36
assert 3*(8+4)==36
assert 3*(9+7//3)<38
assert 3*(9+6//3)<40
print('PASS 7 mixed collar splits, both forbidden heptagon seats, and exact defect/closure inequalities')
