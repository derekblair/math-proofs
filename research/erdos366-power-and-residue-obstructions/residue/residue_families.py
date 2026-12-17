#!/usr/bin/env python3
"""Exact finite tables for two ramified two-prime progressions."""
from math import gcd

def values(m):
    return { (x*x+x+1) % m for x in range(m) }

def residues(p,q,m,t,condition):
    assert pow(p,t,m) == pow(q,t,m) == 1
    return {(a,b) for a in range(t) for b in range(t)
            if condition(a,b) and 3*pow(p,a,m)*pow(q,b,m)%m in values(m)}

a = residues(43,67,11,2,lambda a,b: True)
b = residues(43,67,13,12,lambda a,b: a%2==0 and a%3==b%3)
c = residues(13,73,7,6,lambda a,b: a%3==0)
d = residues(13,73,61,15,lambda a,b: a%3==0)
assert a == {(0,0),(0,1)}
assert sorted(b) == [(0,0),(2,8),(4,4),(6,0),(8,8),(10,4)]
assert {b%3 for a,b in c} == {0,2}
assert {b%3 for a,b in d} == {0,1}
assert pow(43,1,9)==7 and pow(67,1,9)==4 and pow(13,1,9)==4 and pow(73,1,9)==1
for m,r in [(11,a),(13,b),(7,c),(61,d)]:
    print(m, 'quadratic image:', sorted(values(m)))
    print(m, 'survivors:', sorted(r))
print("PASS both infinite progressions")
