#!/usr/bin/env python3
"""Exact external check of the inexpensive grouped Poisson certificate."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
from runpy import run_path

spec = run_path(str(Path(__file__).with_name("replay-poisson-secant.py")))
VAL, CAP = spec["VAL"], spec["CAP"]
targets = list(spec["thresholds"]())
table = spec["exptable"]()
_, old_mass = spec["make_modes"](table)

def lower_dev(k, z):
    m = Q(z, 1024)
    if k == 0:
        return int(m*VAL)
    S = k+m
    q = abs(k-m)/S
    p = q+q**3/3+q**5/5
    if k >= m:
        w = S*((1+q)*p-q)
    else:
        w = S*(q-(1-q)*p-q**7/(7*(1+q)))
    return int(max(Q(0), w)*VAL)

def lower_dev_int(k, z):
    if k == 0:
        return z * (1 << 30)
    x = 1024*k
    s = x+z
    d = abs(x-z)
    if x >= z:
        num = 15*d**2*s**4 + 5*(s+d)*d**3*s**2 + 3*(s+d)*d**5
        den = 15*s**5
    else:
        pos = 105*d**2*s**4*(s+d)
        neg = 35*(s-d)*d**3*s**2*(s+d)+21*(s-d)*d**5*(s+d)+15*d**7
        num, den = max(0,pos-neg), 105*s**5*(s+d)
    return ((1 << 30) * num)//den

def compared_dev(k,z):
    v = lower_dev_int(k,z)
    assert v == lower_dev(k,z), (k,z,v)
    return v

def upper_mass(k):
    if k < 8:
        return old_mass[k]
    root = isqrt(2*k*3141592653*10**9)
    return -(-(VAL*10**9)//root)

blocks = 0
margin = None
for j in range(1, 907):
    l, u = (j-1)**2, min(j*j, CAP)
    assert l < CAP
    mid, radius = l//1024, isqrt(u)//32+1
    totals = [65536]*3
    lo = 0
    while lo < 1600:
        width = 1+max(0, abs(lo-mid)-2*radius)//5
        hi = min(1599, lo+width-1)
        d = compared_dev(hi,l) if 1024*hi < l else compared_dev(lo,u) if u < 1024*lo else 0
        mass = upper_mass(lo)
        for i,(rate,_) in enumerate(targets):
            ix = (min(32768, (rate*d)>>46)//8)*8
            totals[i] += (hi-lo+1)*mass*table[ix]
        blocks += 1
        lo = hi+1
    for got, (rate, target) in zip(totals, targets):
        assert got < target,(j,rate,got,target)
        margin = target-got if margin is None else min(margin,target-got)
assert blocks == 97437
assert margin*10**6//(VAL**2) >= 4789
print(f"2718 exact comparisons, {blocks} count blocks; margin >= {margin*10**6//(VAL**2)}/1000000")
