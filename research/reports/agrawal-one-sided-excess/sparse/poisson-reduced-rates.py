#!/usr/bin/env python3
"""Exact rational signed IV.2 pilot: intensity chords and tilt tangents."""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, exp, isqrt, log
import sys

H = 1 << 40
START = Q(1,64)
ANCHOR = Q(1,16)
A = [Q(1,169),Q(1,144),Q(1,100),Q(1,64),Q(1,49),Q(1,36),Q(1,25),Q(1,16),Q(1,12),
     Q(1,9),Q(1,6),Q(1,4),Q(3,8),Q(1,2),Q(5,8),Q(3,4),Q(7,8)]
T = [None]*len(A)
for i,(a,b) in enumerate(zip(A,A[1:])):
    m = (a+b)/2
    t = Q(isqrt((m.numerator*(1<<24))//m.denominator),1<<12)
    assert t>0
    for j in (i,i+1):
        y = 1/t-1-(A[j]-t*t)/(2*t**3)
        T[j] = y if T[j] is None else min(y,T[j])
T[-1] = min(T[-1],ANCHOR)
assert all(t > 0 for t in T)


for a,t in zip(A,T): print(a.numerator,a.denominator,(t*Q(9,10)*(1<<56)).numerator//(t*Q(9,10)*(1<<56)).denominator)
