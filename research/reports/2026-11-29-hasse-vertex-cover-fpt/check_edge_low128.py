"""Bound each positive job by counting only residues modulo 2^128.

No submitted counts are read until all interval bounds have been formed.
Compile check_edge_low128.c with -O3 -mpopcnt -fPIC -shared.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import ctypes as c
from hashlib import sha256
from math import comb
from pathlib import Path

from check_edge_certificates import ordered, read
from check_edge_curvature import fractional_bounds, initial
from check_interpolation import at

WIDTH = 128
MOD = 1 << WIDTH


def load(path):
    scan = c.CDLL(str(path.resolve())).low128
    scan.argtypes = [c.c_uint, c.c_uint32, c.POINTER(c.c_uint64), c.POINTER(c.c_uint64)]
    scan.restype = None
    return scan


def backward(p, b):
    """Start with p(b), p(b-1), ... even when the last arguments are negative."""
    xs = [at(p, b-i) for i in range(len(p))]
    while xs:
        yield xs[0] % (1 << 64)
        yield (xs[0] % MOD) >> 64
        xs = [u-v for u, v in zip(xs, xs[1:])]


def residues(scan, p, a, b):
    n = b-a
    assert 3 <= len(p) <= 7 and 0 < n < 2**32
    table = (c.c_uint64*(2*len(p)))(*backward(p, b))
    result = (c.c_uint64*3)()
    scan(len(p)-1, n, table, result)
    assert list(table) == list(backward(p, a))
    low, high, tops = result
    total = sum(v*comb(n, k+1) for k, v in enumerate(initial(p, a)))
    # The carry from adding n low 96-bit words is less than n.
    # Their sum is known modulo 2^128 after subtracting the top words.
    bottom = (total - (tops << 96)) % MOD
    assert bottom < n << 96 and tops < n << 32
    residue = bottom + (tops << 96)
    assert max(low, high) <= 64*n and residue <= total
    return low, high, residue


def above(p, a, b, residue):
    """Remove the exact fractional term at 128 from the two bounds."""
    if at(p, b-1) < MOD:
        return 0, 0
    lower = upper = 0
    right = b
    while a < right:
        left = max(a, right*7//10) if right > 4096 else a
        lo, hi = fractional_bounds(p, left, right, WIDTH)
        lower += lo
        upper += hi
        right = left
    # The high popcount is integral. Round the lower endpoint up and
    # the upper endpoint down after subtracting residue / MOD.
    lo = max(0, lower-residue//MOD)
    hi = upper-((residue+MOD-1)//MOD)
    assert lo <= hi
    return lo, hi


def check(path, workers):
    if not __debug__:
        raise RuntimeError("enable assertions")
    scan = load(path)
    rows = ordered()
    weights = Counter(job for row in rows for job in row)
    jobs = sorted(weights)
    limits = {}
    digest = sha256()
    lows = highs = exact = 0
    with ThreadPoolExecutor(workers) as pool:
        results = pool.map(lambda j: residues(scan, j[0], j[1], j[2]+1), jobs)
        for i, (job, counts) in enumerate(zip(jobs, results, strict=True), 1):
            p, a, end = job
            x, y, residue = counts
            lo, hi = above(p, a, end+1, residue)
            copies = weights[job]
            exact += copies*(lo == hi)
            lows += copies*x
            highs += copies*y
            limits[job] = x+y+lo, x+y+hi
            digest.update((repr((job, copies, counts, limits[job]))+"\n").encode("ascii"))
            if i % 500 == 0:
                print(i, "of", len(jobs), flush=True)
    print("Low 64 and next 64", lows, highs, "exact jobs with multiplicity", exact)
    print("Positive bounds", *(sum(weights[j]*limits[j][i] for j in jobs) for i in (0, 1)))
    print("Residue rows SHA-256", digest.hexdigest(), flush=True)
    amounts = read(rows)
    assert limits.keys() == amounts.keys()
    for job, (lo, hi) in limits.items():
        assert lo <= sum(amounts[job]) <= hi, job
    print("Matched", len(limits), "jobs,", weights.total(), "with multiplicity.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path)
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    check(args.library, args.workers)
