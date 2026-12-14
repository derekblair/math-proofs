#!/usr/bin/env python3
"""Cross-check every summand used by the exhaustive k<=12 interlacer audit."""
from itertools import combinations
from math import comb
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / 'source-attack-js'))
from verify_independent import compute_AkS_via_DL, compute_AkS_via_Tk

start = time.perf_counter()
total = 0
for k in range(7, 13):
    for i in range(4, k-2):
        count = 0
        for subset in combinations(range(1,k+1), i):
            s = set(subset)
            dl, tk = compute_AkS_via_DL(k,s), compute_AkS_via_Tk(k,s)
            assert dl == tk
            assert len(dl)-1 == 2*k-i-1
            count += 1
        assert count == comb(k,i)
        total += count
        print(f'PASS k={k} i={i}: all {count} summands DL=Tk, expected degree')
print(f'PASS total={total}; wall_seconds={time.perf_counter()-start:.6f}')
