#!/usr/bin/env python3
"""Independent exact controls and projected relation census for Sidon lifts."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random
import runpy
p = runpy.run_path(str(Path(__file__).with_name(
    "rank-eight-d160-w9-affine-relation-profiles.py")))

def linear_lifts(points):
    buckets = {}
    equations = {}
    twice = set()
    for i,j in combinations(range(len(points)),2):
        d = points[i]^points[j]
        z = (1<<i)^(1<<j)
        if d not in buckets:
            buckets[d] = z
            continue
        if d in twice:
            return 0
        twice.add(d)
        z ^= buckets[d]
        rhs = 1
        while z:
            b = z.bit_length()
            if b not in equations:
                equations[b] = (z,rhs)
                break
            q,t = equations[b]
            z ^= q
            rhs ^= t
        if not z and rhs:
            return 0
    return 1 << (len(points) - len(equations))

def brute(points):
    indices = list(combinations(range(len(points)),2))
    total = 0
    for mask in range(1<<len(points)):
        differences = {(points[i]^points[j], ((mask>>i)^(mask>>j))&1)
                       for i,j in indices}
        total += len(differences)==len(indices)
    return total

def functional_count(R):
    span = [0]
    for v in R:
        if v not in span:
            span += [v^x for x in span]
    index = {v:i for i,v in enumerate(span)}
    d = len(span).bit_length()-1
    N = sum(all((index[v]&l).bit_count()&1 for v in R if v.bit_count()==4)
            for l in range(1<<d))
    return N

if __name__ == '__main__':
    rng = Random(202612040722)
    for _ in range(1400):
        k = rng.randrange(3,10)
        points=rng.sample(range(1<<rng.randrange(max(2,(k-1).bit_length()),8)),k)
        assert linear_lifts(points)==brute(points), points
    print("1400 brute-force agreement controls")
    for d,bank in enumerate(p["code_banks"]()):
        count=Counter((sum(v.bit_count()==4 for v in R), functional_count(R))
                      for R in bank)
        print(f"projected_rank={8-d} codes={len(bank)} possible={sum(n for (w4,l),n in count.items() if l)}")
        print(sorted(count.items()))
