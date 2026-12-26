#!/usr/bin/env python3
"""Combine the exact short-side census with correction difference profiles."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import re
import runpy
import sys

P = Path(__file__).with_name("rank-eight-d160-w9-affine-relation-profiles.py")
p = runpy.run_path(str(P))
bins = {int(a): int(c) for a,c in re.findall(
    r"^forced=(\d+) count=\d+ minTop=\d+ minCombined=(\d+)$",
    sys.stdin.read(), re.M)}
assert 0 in bins and 15 in bins

def minimum(d):
    return min(c for a,c in bins.items() if a <= d)

results = {}
for dim, bank in enumerate(p["code_banks"](3)):
    r = 8-dim
    guaranteed = outside = 255
    for R in bank:
        _,d,_,ms = p["profile"](R)
        pairs = 36-sum((m-1)*c for m,c in ms)
        mc = minimum(d)
        guaranteed = min(guaranteed, mc-pairs)
        outside = min(outside, max(0, mc-((1<<r)-1)))
    results[r] = (guaranteed,outside)

# A rank-four nine-point subset occupies nine of sixteen points.
# For each nonzero shift its pair count is one plus the complement's.
# Direct enumeration independently checks all 11,440 subsets.
D = Counter()
for F in combinations(range(16),9):
    E = set(range(16))-set(F)
    freq = Counter(a^b for a,b in combinations(F,2))
    comp = Counter(a^b for a,b in combinations(E,2))
    assert all(freq[d] == 1+comp[d] for d in range(1,16))
    D[len(comp)] += 1
assert sum(D.values()) == 11440
low = min(minimum(d)-15 for d in D)
results[4] = (low,low)
assert results == {8:(32,0),7:(29,0),6:(27,0),5:(24,14),4:(27,27)}, results
for r in sorted(results):
    print(r,*results[r])
print("min_unpaired",min(g for g,o in results.values()))
print("rank_four_double_direction_histogram",sorted(D.items()))
