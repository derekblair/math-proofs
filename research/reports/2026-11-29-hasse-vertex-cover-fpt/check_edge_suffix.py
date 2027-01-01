"""Split every final slice where the seven complete blocks stop.

Compute both sides from scratch before decoding the proposed totals.
The count above the selected low bits also uses the first fifteen
submitted slices. The suffix itself uses no submitted values.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path

from check_edge_balance import LENGTH, progression, tally
from check_edge_certificates import COUNT, bounds, ordered, read, validate
from check_edge_low256 import MOD, load, residues, total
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


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path, help="library built from check_edge_low256.c")
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    check(args.library, args.workers)
