"""Compute the signed one-edge inspection sum without cancelling opposite visits.

Compile check_edge_scalar.c as a shared library with -O3 -mpopcnt -fPIC -shared.
By default test short ranges. --full counts every value and compares each
submitted slice. Run with assertions enabled. Neither mode runs Lean.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import ctypes as c
from hashlib import sha256
from math import factorial
from pathlib import Path
from time import monotonic

from check_edge_certificates import COUNT, bounds, compare, ordered, read
from check_edge_inspections import cost, visits
from check_edge_tails import END, normalized
from check_interpolation import at


def differences(values):
    while values:
        yield values[0]
        values = [y-x for x, y in zip(values, values[1:])]


def interpolate(values):
    """Expand the Newton basis at zero in ordinary integer coefficients."""
    coeffs = [0]*len(values)
    basis = [1]
    for j, delta in enumerate(differences(values)):
        scale, rem = divmod(delta, factorial(j))
        assert not rem
        for i, x in enumerate(basis):
            coeffs[i] += scale*x
        basis = [x-j*y for x, y in zip([0]+basis, basis+[0])]
    while coeffs[-1] == 0:
        coeffs.pop()
    return tuple(coeffs)


def polynomials():
    # Every nonconstant column is affine. At most six enter a minor.
    weights = Counter()
    for items in zip(*(visits(t) for t in (*range(7), END)), strict=True):
        rows, cols, _ = items[0]
        assert all((r, s) == (rows, cols) for r, s, _ in items)
        p = interpolate([x for _, _, x in items[:-1]])
        assert len(p)-1 == sum(i is not None for i in cols)
        assert at(p, END) == items[-1][2]
        weights[p] += 1
    assert weights.total() == 26025
    return weights


def limbs(p, t, width):
    for x in differences([at(p, t+i) for i in range(len(p))]):
        for k in range(width):
            yield (x >> (64*k)) % (1 << 64)


def load(path):
    scan = c.CDLL(str(path.resolve())).inspect
    scan.argtypes = [c.c_uint, c.c_uint, c.c_uint64, c.POINTER(c.c_uint64)]
    scan.restype = c.c_uint64
    return scan


def count(scan, p, cuts):
    # An absolute coefficient bound at the right endpoint covers the
    # whole nonnegative interval. Higher differences can wrap freely.
    assert 1 <= len(p) <= 7 and 0 <= cuts[0] <= cuts[-1] <= END+1
    bound = at(tuple(map(abs, p)), cuts[-1])
    width = 1 + bound.bit_length()//64
    assert 1 <= width <= 4 and bound < 1 << (64*width-1)
    row = (c.c_uint64 * (len(p)*width))(*limbs(p, cuts[0], width))
    result = []
    for a, b in zip(cuts, cuts[1:]):
        assert a <= b
        amount = scan(len(p)-1, width, b-a, row)
        assert list(row) == list(limbs(p, b, width)), (p, a, b)
        assert b-a <= amount <= 321*(b-a)
        result.append(amount)
    return result


def compute(scan, p):
    if len(p) <= 2 or p[-1] < 0:
        return count(scan, p, [2, END+1])
    job = normalized(p)
    cuts = [2, job[1], *(bounds(job, i)[1] for i in range(COUNT))]
    return count(scan, p, cuts)


def short(scan):
    for degree in range(7):
        for shift in (0, 64, 128, 192):
            for sign in (1, -1):
                p = [sign << shift] + [0]*degree
                if degree:
                    p[-1] = -sign
                cuts = [0, 1, 1, 3, 257]
                assert count(scan, p, cuts) == [
                    sum(cost(at(p, i)) for i in range(a, b)) for a, b in zip(cuts, cuts[1:])]
    print("Matched scalar tests for all degrees, limb widths and both signs.", flush=True)


def full(scan, workers):
    weights = polynomials()
    jobs = sorted(weights, key=lambda p: (-len(p), p))
    start = monotonic()
    prices = {}
    with ThreadPoolExecutor(workers) as pool:
        for i, (p, parts) in enumerate(zip(jobs, pool.map(lambda p: compute(scan, p), jobs),
                                           strict=True), 1):
            prices[p] = parts
            if i % 500 == 0 or i == len(jobs):
                print(f"{i}/{len(jobs)} polynomials in {monotonic()-start:.3f}s", flush=True)
    reconcile(weights, prices)


def reconcile(weights, prices):
    assert weights.keys() == prices.keys()
    total = sum(weights[p]*sum(x) for p, x in prices.items())
    affine = sum(weights[p]*sum(x) for p, x in prices.items() if len(p) <= 2)
    print("Distinct values", len(weights)*(END-1), "with multiplicity", weights.total()*(END-1))
    print("Affine", affine, "nonlinear", total-affine, "all", total, flush=True)

    # Only now use cancellation and normalization to compare the certificates.
    # Dividing a positive integer by a common power of two preserves popcount.
    rows = ordered()
    required = Counter(j for row in rows for j in row)
    amounts = {}
    for p, parts in prices.items():
        if len(p) <= 2 or p[-1] < 0:
            continue
        job = normalized(p)
        if job in required:
            assert len(parts) == COUNT+1
            assert amounts.setdefault(job, parts[1:]) == parts[1:]
    assert amounts == read(rows)
    compare(rows, amounts)
    positive = sum(required[j]*sum(parts) for j, parts in amounts.items())
    print("Positive", positive, "distinct jobs", len(amounts), "slices", len(amounts)*COUNT)
    assert affine == 2961841881949 and total-affine == 149623119873982+positive
    assert total == 189863551316776
    digest = sha256()
    for p in sorted(prices):
        digest.update((repr((p, weights[p], prices[p]))+"\n").encode("ascii"))
    print("Scalar rows SHA-256", digest.hexdigest())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("--workers must be positive")
    scan = load(args.library)
    short(scan)
    if args.full:
        full(scan, args.workers)
