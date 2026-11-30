#!/usr/bin/env python3
"""Exact replay of the grouped Poisson-head guard (an external check)."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
from runpy import run_path

spec = run_path(str(Path(__file__).with_name("replay-poisson-secant.py")))
VAL, CAP = spec["VAL"], spec["CAP"]
logpair, thresholds = spec["logpair"], list(spec["thresholds"]())
table = spec["exptable"]()
logs, mass = spec["make_modes"](table)

blocks = 0
margin = None
for j in range(1, 907):
    l, u = (j-1)**2, min(j*j, CAP)
    assert l < CAP
    vp, vq = logpair(l, 1024)[1] if l else 0, logpair(u, 1024)[1]
    dl, dq = l << 30, u << 30
    mid, radius = l//1024, isqrt(u)//32+1
    totals = [65536]*3
    start = 0
    while start < 1600:
        width = 1+max(0, abs(start-mid)-2*radius)//5
        stop = min(1600, start+width)
        last = stop-1
        if 1024*last < l:
            d = max(0, last*(logs[last][0]-vp-VAL)+dl)
        elif u < 1024*start:
            d = max(0, start*(logs[start][0]-vq-VAL)+dq)
        else:
            d = 0
        for i, (rate, _) in enumerate(thresholds):
            ix = min(32768, (rate*d) >> 46)
            totals[i] += (stop-start)*mass[start]*table[ix]
        blocks += 1
        start = stop
    for got, (rate, target) in zip(totals, thresholds):
        assert got < target, (j, rate, got, target)
        margin = target-got if margin is None else min(margin, target-got)
assert blocks == 97437
print(f"2718 exact comparisons, {blocks} count blocks; margin >= {margin*10**6//(VAL**2)}/1000000")
