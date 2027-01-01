"""Check the magnitude and packed-batch identities in HasseGridPairs.

Use literal word residues on small inputs and the original minor enumeration
for the signed multiplicities. These comparisons run in Python only.
"""
from collections import Counter
from random import Random
from unittest.mock import patch

import check_grid_minors as minors
from check_grid import corrections, dimensions, groups, valuation, valuation_sum
from check_grid_absolute import packed, positive_sum, powers, tails
from check_grid_det import popcount
from check_interpolation import at, entries


def inspection(W, z):
    bits = (z % (1 << (W+1))).bit_count()
    return bits + 2*(bits == 0)


def check_signed():
    count = 0
    for W in range(16):
        for z in range(-(1 << W), 1 << W):
            compact = z.bit_count() if z >= 0 else W+2-z.bit_count()-valuation(-z)
            assert popcount(W, z) == compact
            assert inspection(W, z) == compact + 2*(z == 0)
            count += 1
    return count


def pack(w, xs):
    assert all(0 <= x < 1 << w for x in xs)
    return sum(x << (i*w) for i, x in enumerate(xs))


def check_batches(count):
    rng = Random(18749)
    for _ in range(count):
        W = rng.randrange(100)
        e = rng.randrange(W+1)
        n = rng.randrange(64)
        pairs, singles = rng.randrange(99), rng.randrange(99)
        xs = [rng.randint(1, 1 << (W-e)) for _ in range(n)]
        direct = sum((pairs+singles)*inspection(W, x << e) +
                     pairs*inspection(W, -(x << e)) for x in xs)
        zeros = sum(map(valuation, xs)) + n*e
        ones = pack(W-e+1, xs).bit_count()
        assert direct == pairs*((W+2)*n-zeros) + singles*ones
    return count


def check_orientations(h, t):
    """Record every determinant reaching the original inspection helper."""
    M, c, W, _ = dimensions(h, 3)
    D, B = entries(h)
    observed, predicted = Counter(), Counter()

    def record(width, z):
        observed[z] += 1
        return popcount(width, z)

    with patch.object(minors, "popcount", record):
        bits, failures = minors.minors_extra(M, c, W, lambda i, j: D[i][j]+t*B[i][j])
    for p, pairs, singles in groups(h):
        x = at(p, t)
        predicted[x] += pairs+singles
        if pairs:
            predicted[-x] += pairs
    assert predicted == observed
    assert corrections(h, W, t, t, exact=True) == (bits, bits, failures)
    return sum(observed.values())


def check_endpoint(h):
    """Check the normalized jobs in a final window, including the scalar
    prefix and two full blocks for every nonconstant polynomial.
    """
    _, _, W, end = dimensions(h, 3)
    start, block = end-16, 8
    for p, pairs, _ in groups(h):
        if pairs:
            assert valuation_sum(p, start, end) == sum(
                valuation(at(p, t)) for t in range(start, end+1))
    floor, _, failures = corrections(h, W, start, end)
    assert failures == 0
    jobs = tails(h, start, end)
    total = floor
    for job, weight in jobs.items():
        p, lo, hi = job
        assert (lo, hi) == (start, end)
        xs = [at(p, t) for t in range(lo, hi+1)]
        size = (max(max(xs), (block-1)**6).bit_length()+7)//8
        for i in (1, 1+block):
            assert packed(p, lo+i, powers(block, size)) == pack(8*size, xs[i:i+block])
        count = positive_sum(job, block)
        assert count == sum(x.bit_count() for x in xs)
        total += weight*(count-len(xs))
    assert corrections(h, W, start, end, exact=True) == (total, total, 0)
    return len(jobs)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print(f"Matched {check_signed()} signed words and {check_batches(2500)} packed batches.")
    visits = sum(check_orientations(h, t) for h in range(3) for t in (1, dimensions(h, 3)[3]))
    print(f"Matched signed multiplicities for {visits} visits at first and last grid points.")
    for h in (1, 2):
        print(f"Matched {check_endpoint(h)} normalized jobs over the last 17 points at h={h}.")
