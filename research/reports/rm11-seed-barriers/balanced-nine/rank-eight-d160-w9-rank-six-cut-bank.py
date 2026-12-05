#!/usr/bin/env python3
"""Necessary twelve-site cut filter for a nine-site correction of affine rank >=6."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import runpy
import sys
rank = runpy.run_path(str(Path(__file__).with_name(
    "rank-eight-d160-w9-affine-relation-profiles.py")))["rank"]

def category(D):
    if not D:
        return "no cut"
    r = rank(D)
    if r <= 2:
        return "one plane"
    if r == 3:
        return "one three-space"
    if r != 4 or len(D) > 6:
        return "reject"
    # In rank four, an admissible partition must cover rank two on each
    # side. Generate one plane from a pair in D, then test its complement.
    for a,b in combinations(D,2):
        P = {a,b,a^b}
        if rank(set(D)-P) <= 2:
            return "two independent planes"
    return "reject"

if __name__ == '__main__':
    C = Counter()
    for line in sys.stdin:
        e = list(map(int,line.split()))
        assert len(e)==8
        X = [0,1,2,4,8,16,32,64,*e[:4]]
        assert len(set(X))==12
        D = []
        for d in range(1,128):
            w = sum((d&x).bit_count()%2 for x in X)
            if min(w,12-w)<=2:
                D.append(d)
        s = category(D)
        C[s] += 1
        if s != "reject":
            print(line.rstrip())
    print(dict(sorted(C.items())),file=sys.stderr)
