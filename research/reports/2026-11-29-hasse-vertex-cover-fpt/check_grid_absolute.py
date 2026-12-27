"""Sum the last uncertainty in check_grid.grid_interval exactly.

The Python model predicts the original stack program's duration. This
calculation neither runs that program nor certifies its timing formulas.
By default check small examples. Use --full for the large h=2, n=3 grid.
The optional --gmp switch uses the system's 64-bit Linux libgmp for two
array primitives. No external package is needed for the default path.
"""
import argparse
import json
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from math import comb
from multiprocessing import Pool
from pathlib import Path
import sys
from time import monotonic

from check_grid import corrections, dimensions, grid_interval, groups
from check_interpolation import at


def tails(h, lo, hi):
    """Map normalized polynomials and first positive-tail points to weights.

    corrections() charges one bit per unpaired value on nonconstant
    tails in its lower bound. A common power of two neither changes the
    end of the exceptional prefix nor changes any positive bit count.
    """
    jobs = Counter()
    for p, _, weight in groups(h):
        if not weight or len(p) == 1:
            continue
        first = max(lo, 1 + sum(map(abs, p[:-1])) // p[-1])
        if first <= hi:
            scale = min(c & -c for c in p if c)
            jobs[tuple(c // scale for c in p), first, hi] += weight
    return jobs


@lru_cache(maxsize=64)
def powers(block, size):
    """Lane i in row j is i**j. Every minor has degree at most six."""
    return tuple(int.from_bytes(b"".join((i**j).to_bytes(size, "little")
                                         for i in range(block)), "little")
                 for j in range(7))


def packed(p, x, basis):
    """Evaluate p(x+i) in parallel by expanding in powers of i."""
    return sum(basis[j] * sum(c * comb(k, j) * x**(k-j)
                              for k, c in enumerate(p) if k >= j)
               for j in range(len(p)))


def python_sum(row, blocks):
    total = 0
    for _ in range(blocks-1):
        total += row[0].bit_count()
        for j in range(len(row)-1):
            row[j] += row[j+1]
    return total + row[0].bit_count(), row[0]


@lru_cache(None)
def gmp_ops():
    import ctypes as c

    limb, length = c.c_ulong, c.c_long
    if sys.platform != "linux" or sys.byteorder != "little" or c.sizeof(limb) != 8:
        raise RuntimeError("--gmp requires little-endian 64-bit Linux")
    lib = c.CDLL("libgmp.so.10")
    if c.c_int.in_dll(lib, "__gmp_bits_per_limb").value != 64:
        raise RuntimeError("unexpected GMP limb width")
    ptr = c.POINTER(limb)
    add, ones = lib.__gmpn_add_n, lib.__gmpn_popcount
    add.argtypes, add.restype = [ptr, ptr, ptr, length], limb
    ones.argtypes, ones.restype = [ptr, length], limb
    return add, ones


def gmp_sum(row, blocks, nbytes):
    """Fixed-size, disjoint unsigned arrays. Only exact aliasing on add."""
    from ctypes import c_ulong

    add, ones = gmp_ops()
    limbs = (nbytes+7)//8
    array = c_ulong * limbs
    words = [array.from_buffer_copy(v.to_bytes(8*limbs, "little")) for v in row]
    steps = tuple(zip(words, words[1:]))
    head = words[0]
    total = 0
    for _ in range(blocks-1):
        total += ones(head, limbs)
        for a, b in steps:
            if add(a, a, b, limbs):
                raise ArithmeticError("packed difference overflow")
    return total + ones(head, limbs), int.from_bytes(head, "little")


def positive_sum(job, block=4096, gmp=False):
    """Return the unweighted sum of popcounts on the positive tail.

    Above the triangle threshold every derivative is positive through
    degree d. Indeed the falling factorial for any lower term is at
    most that of the leading term. Thus forward differences of stride B
    are nonnegative, and Δ^j p(t) ≤ p(t+jB) by binomial expansion of
    the shift. A lane holding the latter at the largest argument below
    suffices for every initialization, subtraction and addition. Count
    before updating, updating in ascending order of difference.
    """
    p, lo, hi = job
    d = len(p)-1
    assert 1 <= d <= 6 and p[-1] > 0 and lo <= hi and block > 0
    assert lo*p[-1] > sum(map(abs, p[:-1]))
    blocks, extra = divmod(hi-lo+1, block)
    prefix = sum(at(p, t).bit_count() for t in range(lo, lo+extra))
    if not blocks:
        return prefix
    lo += extra
    # The shared monomial basis also needs room for i^6.
    size = (max(at(p, hi+d*block), (block-1)**6).bit_length()+7)//8
    basis = powers(block, size)
    values = [packed(p, lo+k*block, basis) for k in range(d+1)]
    row = []
    while values:
        row.append(values[0])
        values = [b-a for a, b in zip(values, values[1:])]
    if gmp:
        total, last = gmp_sum(row, blocks, size*block)
    else:
        total, last = python_sum(row, blocks)
    assert last == packed(p, hi-block+1, basis)
    return prefix + total


def check(gmp=False):
    """Check all h=1 points, h=2 exceptions and a far endpoint window."""
    for h, lo, hi, block in [(0, 1, 52, 8), (1, 1, dimensions(1, 3)[3], 256),
                              (2, 1, 16, 8), (2, 60555253, 60555268, 8)]:
        W = dimensions(h, 3)[2]
        floor, ceiling, zeros = corrections(h, W, lo, hi)
        exact, same, failures = corrections(h, W, lo, hi, exact=True)
        assert exact == same and zeros == failures and floor <= exact <= ceiling
        jobs = tails(h, lo, hi)
        total = floor
        for job, weight in jobs.items():
            _, start, end = job
            count = positive_sum(job, block)
            if gmp:
                assert count == positive_sum(job, block, True)
            total += weight * (count - (end-start+1))
        assert total == exact
        print(f"h={h} [{lo},{hi}] ones {total}, zeros {zeros}", flush=True)

    # Exercise all difference orders using the full-size blocks. The
    # leading 17 points take the scalar path and 11 blocks follow.
    G = dimensions(2, 3)[3]
    start = G-11*4096-16
    jobs = tails(2, start, G)
    for degree in range(1, 7):
        p = max((p for p, _, _ in jobs if len(p) == degree+1), key=lambda p: at(p, G))
        exact = sum(at(p, t).bit_count() for t in range(start, G+1))
        assert positive_sum((p, start, G)) == exact
        if gmp:
            assert positive_sum((p, start, G), gmp=True) == exact
    print("Matched 45,073 points for each degree from one to six.", flush=True)


def evaluate(args):
    index, job, gmp = args
    return index, positive_sum(job, gmp=gmp)


def resume(path, jobs):
    """Validate a private checkpoint against the exact ordered job list."""
    if not path.exists():
        return {}
    saved = {}
    with path.open("rb") as stream:
        for line in stream:
            if not line.endswith(b"\n"):
                raise ValueError("incomplete final checkpoint line")
            i, total, _ = line.split()
            i, total = int(i), int(total)
            if i in saved or not 0 <= i < len(jobs) or line != record(i, jobs[i], total):
                raise ValueError("invalid or stale checkpoint")
            saved[i] = total
    return saved


def record(i, job, total):
    digest = sha256(repr((i, job, total)).encode()).hexdigest()
    return f"{i} {total} {digest}\n".encode()


def full(path, processes, gmp):
    h, n = 2, 3
    G = dimensions(h, n)[3]
    weights = tails(h, 1, G)
    jobs = sorted(weights, key=lambda job: (-len(job[0]), job))
    saved = resume(path, jobs)
    print(f"{len(jobs)} jobs, {len(saved)} resumed", flush=True)
    pending = [(i, job, gmp) for i, job in enumerate(jobs) if i not in saved]
    start = monotonic()
    if pending:
        with Pool(processes) as pool, path.open("ab" if path.exists() else "xb") as stream:
            for i, total in pool.imap_unordered(evaluate, pending):
                stream.write(record(i, jobs[i], total))
                stream.flush()
                saved[i] = total
                if len(saved) % 250 == 0:
                    print(f"{len(saved)} jobs in {monotonic()-start:.1f}s", flush=True)
    assert saved == resume(path, jobs)
    correction = sum(weights[job] * (saved[i] - (G-job[1]+1)) for i, job in enumerate(jobs))
    low, high, failures = grid_interval(h, n)
    assert 0 <= correction <= high-low and failures == 5
    # Sort by job index so process count and resume order have no effect.
    digest = sha256()
    for i, job in enumerate(jobs):
        p, lo, hi = job
        count = hi-lo+1
        assert count <= saved[i] <= count*at(p, hi).bit_length()
        digest.update(record(i, job, saved[i]))
    print(f"h={h} n={n} G={G} low={low} correction={correction} grid={low+correction}")
    return dict(jobs=len(jobs), evaluations=sum(G-job[1]+1 for job in jobs),
                sorted_records_sha256=digest.hexdigest(), correction=correction,
                grid=str(low+correction))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gmp", action="store_true", help="use system Linux libgmp.so.10")
    parser.add_argument("--full", type=Path, metavar="CHECKPOINT",
                        help="compute h=2 n=3 with an exclusive private checkpoint path")
    parser.add_argument("--processes", type=int, default=1)
    args = parser.parse_args()
    if args.processes <= 0:
        parser.error("--processes must be positive")
    check(args.gmp)
    if args.full:
        result = full(args.full, args.processes, args.gmp)
        expected = json.loads(Path(__file__).with_name("clock-predictions.json").read_text())
        assert result == expected["grid_2_3"]
        print("Matched all job records and the absolute grid prediction.")
