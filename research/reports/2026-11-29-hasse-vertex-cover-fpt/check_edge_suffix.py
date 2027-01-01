"""Split every final slice where the seven complete blocks stop.

Compute both sides from scratch before decoding the proposed totals.
The count above the selected low bits also uses the first fifteen
submitted slices. The suffix itself uses no submitted values.
With --direct, compare against a forward count of the high parts
and the suffix for all sextics and one job in each nonempty batch.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import ctypes as c
from hashlib import sha256
from pathlib import Path

from check_edge_balance import LENGTH, progression, tally
from check_edge_certificates import COUNT, bounds, ordered, read, validate
from check_edge_low256 import MOD, load, residues, total
from check_edge_scalar import limbs
from check_interpolation import at


def split(scan, job):
    p, first, last = job
    start, end = bounds(job, COUNT-1)
    cut = first+8*LENGTH
    assert start < cut < end == last+1
    assert all(at(p[i:], first) >= 0 for i in range(len(p))) and at(p, last) < MOD
    left = residues(scan, p, start, cut)
    right = residues(scan, p, cut, end)
    assert left[1] + right[1] == total(p, start, end-start)
    return left, right


def residual(job, parts, left, right):
    """Return forced low, remaining high and complete suffix counts."""
    p, first, last = job
    assert len(parts) == COUNT and sum(left)+sum(right) == parts[-1]
    width = at(p, last).bit_length()
    credits = [tally(*progression(p, first+r)) for r in range(8)]
    ones, zeros = (sum(column)*LENGTH for column in zip(*credits, strict=True))
    high = sum(parts[:-1])+sum(left)-ones
    suffix = sum(right)
    assert 0 <= high <= 8*LENGTH*width-ones-zeros
    assert 0 <= suffix <= (last+1-first-8*LENGTH)*width
    return ones, high, suffix


def check(path, workers):
    if not __debug__:
        raise RuntimeError("enable assertions")
    rows = ordered()
    weights = Counter(j for row in rows for j in row)
    scan = load(path)
    jobs = sorted(weights)
    digest = sha256()
    counts = {}
    with ThreadPoolExecutor(workers) as pool:
        results = pool.map(lambda j: split(scan, j), jobs)
        for i, (job, pair) in enumerate(zip(jobs, results, strict=True), 1):
            counts[job] = pair[0][0], pair[1][0]
            digest.update((repr((job, weights[job], pair))+"\n").encode("ascii"))
            if i % 500 == 0 or i == len(jobs):
                print(i, "of", len(jobs), flush=True)
    print("Split slices SHA-256", digest.hexdigest())
    proposed = read(rows)
    validate(rows, proposed)
    totals = [0, 0, 0]
    lengths = [0, 0]
    for job in jobs:
        start, end = bounds(job, COUNT-1)
        cut = job[1]+8*LENGTH
        lengths[0] += (cut-start)*weights[job]
        lengths[1] += (end-cut)*weights[job]
        for i, n in enumerate(residual(job, proposed[job], *counts[job])):
            totals[i] += n*weights[job]
    assert lengths[1] + 8*LENGTH*weights.total() == 612032081495
    assert sum(totals) == 37278589560845 and totals[0] == 5725672701952
    assert totals[1]+totals[2] == 31552916858893
    print("Arguments on each side with repetitions", *lengths)
    print("Low, high, suffix ones with repetitions", *totals)
    print("Batch 252", *residual(rows[252][0], proposed[rows[252][0]], *counts[rows[252][0]]))


def load_remaining(path):
    scan = c.CDLL(str(path.resolve())).remaining
    scan.argtypes = [c.c_uint, c.c_uint32, c.c_uint32, c.POINTER(c.c_uint32),
                     c.POINTER(c.c_uint64), c.POINTER(c.c_uint64)]
    scan.restype = None
    return scan


def direct(scan, job, cut, drops):
    """Count upper words and the suffix without using any proposed entry."""
    p, a, b = job
    assert 0 <= a <= b and 0 < len(p) <= 7 and 0 <= cut <= b-a+1 < 2**32 and cut % 8 == 0
    assert len(drops) == 8 and all(0 <= shift < 64 for shift in drops)
    assert at(p, a) > 0 and all(at(p[i:], a) >= 0 for i in range(len(p))) and at(p, b) < MOD
    table = (c.c_uint64*(4*len(p)))(*limbs(p, a, 4))
    totals = (c.c_uint64*9)()
    scan(len(p)-1, cut, b-a+1, (c.c_uint32*8)(*drops), table, totals)
    assert list(table) == list(limbs(p, b+1, 4))
    return tuple(totals)


def check_direct(library, path, workers):
    """Cross-check every sextic and the first job of every nonempty batch."""
    if not __debug__:
        raise RuntimeError("enable assertions")
    rows = ordered()
    sextics = {job for row in rows for job in row if len(job[0]) == 7}
    heads = [row[0] for row in rows if row]
    jobs = sorted(sextics.union(heads))
    scan, back = load_remaining(path), load(library)

    def measure(job):
        p, a, _ = job
        classes = [progression(p, a+r) for r in range(8)]
        drops = [3+d+w for d, _, w in classes]
        full = direct(scan, job, 8*LENGTH, drops)
        left, right = split(back, job)
        assert full[8] == sum(right[0])
        return full, left[0], right[0]

    with ThreadPoolExecutor(workers) as pool:
        records = {}
        for i, (job, record) in enumerate(zip(jobs, pool.map(measure, jobs), strict=True), 1):
            records[job] = record
            if i % 25 == 0 or i == len(jobs):
                print(i, "of", len(jobs), flush=True)
    proposed = read(rows)
    digest = sha256()
    totals = Counter()
    for job, (full, left, right) in records.items():
        _, high, suffix = residual(job, proposed[job], left, right)
        assert (sum(full[:8]), full[8]) == (high, suffix), job
        totals.update(high=high, suffix=suffix, arguments=job[2]-job[1]+1)
        digest.update((repr((job, full))+"\n").encode("ascii"))
    print("Nonempty batches", len(heads), "distinct sextics", len(sextics),
          "distinct jobs", len(jobs), "by degree", sorted(Counter(len(j[0])-1 for j in jobs).items()))
    print("Direct residual", dict(totals))
    print("Direct rows SHA-256", digest.hexdigest())


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path, help="library built from check_edge_low256.c")
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--direct", type=Path, help="cross-check selected jobs with check_edge_balance.c")
    args = parser.parse_args()
    if args.direct:
        check_direct(args.library, args.direct, args.workers)
    else:
        check(args.library, args.workers)
