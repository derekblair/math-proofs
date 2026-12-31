"""Fix every positive job by counting residues modulo 2^256.

Every job polynomial is increasing on its interval and stays below 2^256,
so no bit above the counted word exists. The counted ones are therefore the
whole positive total and the interval for each job is a single point.
No submitted counts are read until every job total has been formed.
Compile check_edge_low256.c with -O3 -mpopcnt -fPIC -shared.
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

WIDTH = 256
LIMBS = 4
MOD = 1 << WIDTH
TOP = 192  # bits per low word below the summed top word


def load(path):
    scan = c.CDLL(str(Path(path).resolve())).low256
    scan.argtypes = [c.c_uint, c.c_uint32, c.POINTER(c.c_uint64), c.POINTER(c.c_uint64)]
    scan.restype = None
    return scan


def words(value):
    """Little-endian 64-bit words of a residue modulo 2^256."""
    value %= MOD
    return [(value >> (64*i)) & (2**64-1) for i in range(LIMBS)]


def backward(p, b):
    """Start with p(b), p(b-1), ... even when the last arguments are negative."""
    xs = [at(p, b-i) for i in range(len(p))]
    while xs:
        yield from words(xs[0])
        xs = [u-v for u, v in zip(xs, xs[1:])]


def total(p, a, n):
    """The exact integer sum of p over the n arguments from a."""
    return sum(v*comb(n, k+1) for k, v in enumerate(initial(p, a)))


def residues(scan, p, a, b):
    """Word popcounts and the exact sum of the residues on [a,b)."""
    n = b-a
    assert 3 <= len(p) <= 7 and 0 < n < 2**32
    table = (c.c_uint64*(LIMBS*len(p)))(*backward(p, b))
    result = (c.c_uint64*(LIMBS+2))()
    scan(len(p)-1, n, table, result)
    assert list(table) == list(backward(p, a))
    counts = list(result)
    low, tops = counts[:LIMBS], counts[LIMBS+1] << 64 | counts[LIMBS]
    whole = total(p, a, n)
    # Adding n words of TOP bits carries less than n into the top word.
    # Their sum is known modulo 2^256 after removing the top words.
    bottom = (whole - (tops << TOP)) % MOD
    assert bottom < n << TOP and tops < n << 64
    residue = bottom + (tops << TOP)
    assert max(low) <= 64*n and residue <= whole
    return low, residue


def above(p, a, b, residue):
    """Remove the exact fractional term at WIDTH from the two bounds."""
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
    assert max(at(job[0], job[2]).bit_length() for job in jobs) < WIDTH
    limits = {}
    digest = sha256()
    lows = [0]*LIMBS
    exact = 0
    with ThreadPoolExecutor(workers) as pool:
        results = pool.map(lambda j: residues(scan, j[0], j[1], j[2]+1), jobs)
        for i, (job, counts) in enumerate(zip(jobs, results, strict=True), 1):
            p, a, end = job
            low, residue = counts
            lo, hi = above(p, a, end+1, residue)
            copies = weights[job]
            exact += copies*(lo == hi)
            for k in range(LIMBS):
                lows[k] += copies*low[k]
            limits[job] = sum(low)+lo, sum(low)+hi
            digest.update((repr((job, copies, counts, limits[job]))+"\n").encode("ascii"))
            if i % 500 == 0:
                print(i, "of", len(jobs), flush=True)
    print("Word popcounts", *lows, "exact jobs with multiplicity", exact)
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
