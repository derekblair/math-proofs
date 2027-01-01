"""Recompute terminal slices at the exact Lean field width and block length.

Use the installed Linux GMP primitives from check_grid_absolute for addition
and popcount. No proposed amounts enter the computation. Check the last
block as an integer against direct field packing before comparing the counts.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from math import comb
from multiprocessing import Pool

from check_edge_certificates import COUNT, bounds, compare, ordered, read
from check_edge_packed import BLOCK, check_sources
from check_edge_scalar import differences
from check_edge_tails import field_width
from check_grid_absolute import gmp_sum
from check_interpolation import at


@lru_cache(maxsize=8)
def basis(width, length, degree):
    """Pack i choose j in field i, using its unit difference i choose (j-1)."""
    assert width > 0 and length > 0 and degree >= 0
    result = []
    previous = 0
    for j in range(degree+1):
        numerator = (comb(length, j) << (width*length))-int(j == 0)-(previous << width)
        previous, remainder = divmod(numerator, (1 << width)-1)
        assert not remainder
        result.append(previous)
    return result


def value(p, start, kernels):
    """Expand the polynomial at start in unit-stride binomial coefficients."""
    column = [at(p, start+i) for i in range(len(p))]
    return sum(x*y for x, y in zip(differences(column), kernels, strict=True))


def direct(p, start, width, length):
    """Concatenate by shifts in a balanced tree, with no byte padding."""
    fields = [at(p, start+i) for i in range(length)]
    assert fields and min(fields) >= 0 and max(fields).bit_length() <= width
    while len(fields) > 1:
        tail = fields[-1:] if len(fields) % 2 else []
        fields = [x | (y << width) for x, y in zip(fields[::2], fields[1::2])] + tail
        width *= 2
    return fields[0]


def count(p, start, end, width, block):
    """Count [start, end) with a short initial block, then equal blocks."""
    assert start < end and width > 0 and block > 0
    n, r = divmod(end-start, block)
    prefix = 0
    if r:
        word = value(p, start, basis(width, r, len(p)-1))
        assert word == direct(p, start, width, r)
        prefix = word.bit_count()
    if not n:
        return prefix, 0
    kernels = basis(width, block, len(p)-1)
    seeds = [value(p, start+r+i*block, kernels) for i in range(len(p))]
    row = list(differences(seeds))
    assert min(row) >= 0
    # An auxiliary difference can refer past the interval. Allow room for
    # the row after n updates. GMP also checks every carry independently.
    capacity = max(row).bit_length() + (len(p)-1)*n.bit_length() + len(p).bit_length()
    total, last = gmp_sum(row, n, (capacity+7)//8)
    assert last == direct(p, end-block, width, block)
    return prefix, total


def terminal(job):
    p, _, end = job
    a, b = bounds(job, COUNT-1)
    width = field_width(at(p, end))
    assert b == end+1
    return count(p, a, b, width, BLOCK)


def check(processes):
    if not __debug__:
        raise RuntimeError("enable assertions")
    check_sources()
    rows = ordered()
    weights = Counter(job for row in rows for job in row)
    # Keep equal kernels close together without holding every width in memory.
    jobs = sorted(weights, key=lambda j: (field_width(at(j[0], j[2])), len(j[0]), j))
    totals = Counter()
    digest = sha256()
    amounts = {}
    blocks = short = prefix_bits = 0
    with Pool(processes) as pool:
        for i, (job, pair) in enumerate(zip(jobs, pool.imap(terminal, jobs, chunksize=8), strict=True), 1):
            a, b = bounds(job, COUNT-1)
            n, r = divmod(b-a, BLOCK)
            blocks += n
            short += bool(r)
            prefix_bits += pair[0]*weights[job]
            amounts[job] = sum(pair)
            totals[len(job[0])-1] += weights[job]*sum(pair)
            digest.update((repr((job, weights[job], pair))+"\n").encode("ascii"))
            if i % 500 == 0:
                print("Computed", i, "of", len(jobs), flush=True)
    expected = read(rows)
    assert amounts == {job: parts[-1] for job, parts in expected.items()}
    print("Matched terminal slices", len(jobs), "with repeats", weights.total(),
          "full blocks", blocks, "nonempty short blocks", short)
    print("Weighted totals", dict(sorted(totals.items())), "sum", totals.total(),
          "including short blocks", prefix_bits)
    print("Terminal slice SHA-256", digest.hexdigest())
    compare(rows, expected)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--processes", type=int, default=1)
    check(parser.parse_args().processes)
