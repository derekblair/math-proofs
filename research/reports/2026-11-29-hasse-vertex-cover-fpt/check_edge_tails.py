"""Recompute the nonlinear single visits after opposite-code cancellation.

The optional full pass uses the existing packed arithmetic in memory.
No saved totals enter that computation. The checks here concern grid
prices and predicted budgets, without executing a controller.
"""
import argparse
from collections import Counter
from itertools import permutations
import json
from math import comb
from multiprocessing import Pool
from pathlib import Path
from time import monotonic

from check_edge_inspections import BASE, LAST, cost, visits
from check_grid import groups, valuation_sum
from check_grid_absolute import positive_sum, tails
from check_interpolation import at

HERE = Path(__file__).resolve().parent
END = LAST - 3
N = END - 1


def decode(x):
    digits = []
    while x:
        a = (x+BASE//2) % BASE - BASE//2
        digits.append(a)
        x = (x-a)//BASE
    return tuple(digits)


def split():
    rows = [Counter() for _ in range(256)]
    for _, cols, x in visits(BASE):
        mask = sum(1 << c for c in cols if c is not None)
        if mask.bit_count() > 1:
            rows[mask//4][x] += 1
    for row in rows:
        pairs, singles = Counter(), Counter()
        for x, count in row.items():
            if x < 0:
                assert count <= row[-x]
                pairs[decode(-x)] += count
            else:
                assert x > 0
                if count > row[-x]:
                    singles[decode(x)] += count-row[-x]
        assert 2*pairs.total()+singles.total() == row.total()
        yield pairs, singles


def normalized(p):
    scale = min(a & -a for a in p if a)
    q = tuple(a//scale for a in p)
    start = max(2, 1+sum(map(abs, q[:-1]))//q[-1])
    return q, start, END


def collect():
    jobs = Counter()
    for _, singles in split():
        for p, copies in singles.items():
            jobs[normalized(p)] += copies
    original = Counter()
    for (p, start, end), copies in tails(2, 1, END).items():
        if len(p) > 2:
            original[p, max(2, start), end] += copies
    assert jobs == original
    assert len(jobs) == 9970 and jobs.total() == 10107
    return jobs


def evaluate(args):
    job, gmp = args
    return job, positive_sum(job, gmp=gmp)


def full(processes, gmp):
    weights = collect()
    jobs = sorted(weights, key=lambda job: (-len(job[0]), job))
    begin = monotonic()
    totals, degrees = Counter(), Counter()
    with Pool(processes) as pool:
        for job, count in pool.imap_unordered(evaluate, ((job, gmp) for job in jobs)):
            p, start, end = job
            assert job not in totals and end-start+1 <= count <= (end-start+1)*at(p, end).bit_length()
            totals[job] = count
            degrees[len(p)-1] += count*weights[job]
            if len(totals) % 1000 == 0:
                print(f'{len(totals)} jobs in {monotonic()-begin:.1f}s', flush=True)
    assert totals.keys() == weights.keys()
    print('Nonlinear single bit counts by degree', sorted(degrees.items()), flush=True)
    print('Weighted total', degrees.total(), flush=True)
    assert degrees.total() == 37278589560845
    print('Matched', sum(hi-lo+1 for _, lo, hi in totals), 'distinct values.')


def depth(k, x):
    return min(k, (x & -x).bit_length()-1) if x else k


def shift(p):
    return tuple(sum(comb(j, i)*p[j] for j in range(i, len(p))) for i in range(len(p)))


def dyadic(p, n, k=318, fuel=160):
    """Mirror the clipped valuation sum on 0 <= i < n in Lean."""
    assert fuel > 0
    if not k or n <= 1:
        return n*depth(k, p[0])
    if all(c % 2 == 0 for c in p):
        return n+dyadic(tuple(c//2 for c in p), n, k-1, fuel-1)

    def branch(q, size):
        if q[0] % 2:
            return 0
        return dyadic(tuple(c << i for i, c in enumerate(q)), size, k, fuel-1)
    return branch(p, (n+1)//2) + branch(shift(p), n//2)


def field_width(endpoint):
    """Mirror the eight probes and compare with the exact binary length."""
    a = 0
    for k in range(7, -1, -1):
        mid = a + (1 << k)
        if endpoint >= 1 << mid:
            a = mid
    assert 0 < endpoint < 1 << (a+1) and a+1 == endpoint.bit_length()
    return a+1


def batches():
    pairs, singles = Counter(), Counter()
    rows = []
    for paired, single in split():
        pairs.update(paired)
        singles.update(single)
        valuations = prefix = charges = fields = 0
        for p, copies in paired.items():
            assert len(p) <= 6 and at(tuple(map(abs, p)), END) < 2**318
            subtotal = dyadic(shift(shift(p)), N)
            assert subtotal == valuation_sum(p, 2, END)
            valuations += copies*subtotal
        for p, copies in single.items():
            q, start, _ = normalized(p)
            assert len(q) <= 7 and 2 <= start <= END and 0 < at(p, END) < 2**222
            assert all(at(q[i:], start) > 0 for i in range(len(q)))
            assert at(q, BASE)*min(a & -a for a in p if a) == at(p, BASE)
            prefix += copies*(start-2)
            charges += copies*sum(cost(at(p, t)) for t in range(2, start))
            fields += copies*(END-start+1)*field_width(at(q, END))
        rows.append([paired.total(), valuations, single.total(), prefix, charges, fields])
    expected = [(p, a, b) for p, a, b in groups(2) if len(p) > 2]
    assert pairs == Counter({p: a for p, a, _ in expected if a})
    # A polynomial can occur as both a raw and an augmented minor.
    ordinary = Counter()
    for p, _, copies in expected:
        ordinary[p] += copies
    assert singles == +ordinary
    return rows


def parallel_count(words, x):
    """Mirror ParallelBits.count, including both fallback guards."""
    length = 32*words
    if length >= 2**32-1 or x.bit_length() > length:
        return x.bit_count()
    all_bits = (1 << length) - 1
    for w in (1, 2, 4, 8, 16):
        mask = all_bits // ((1 << w) + 1)
        x = (x & mask) + ((x >> w) & mask)
    return x % (2**32-1)


def packed_window(p, start, end, block):
    """Use the exact field width and allow signed intermediate differences."""
    width = field_width(at(p, end))
    n, extra = divmod(end-start+1, block)
    total = sum(parallel_count(8, at(p, start+i)) for i in range(extra))
    start += extra
    words = (width*block+31)//32

    def pack(t):
        return sum(at(p, t+i) << (width*i) for i in range(block))

    row = []
    samples = [pack(start+block*i) for i in range(len(p))]
    while samples:
        row.append(samples[0])
        samples = [b-a for a, b in zip(samples, samples[1:])]
    for i in range(n):
        assert row[0] == pack(start+i*block)
        total += parallel_count(words, row[0])
        row = [a+b for a, b in zip(row, row[1:])] + row[-1:]
    return total


def packed_predictions():
    jobs = collect()
    source = (HERE.parents[2] / 'lean' / 'HasseCoverChecks.lean').read_text()
    for d in range(2, 7):
        p = max((p for p, _, _ in jobs if len(p) == d+1), key=lambda p: at(p, END))
        total = sum(at(p, t).bit_count() for t in range(END-127, END+1))
        for block in (16, 19):
            assert packed_window(p, END-127, END, block) == total
        assert f'({list(p)}, {total})' in source
        yield f'EdgePacked degree {d} width {field_width(at(p, END))} final 128 bits {total}.'


def predictions(rows):
    for b, row in enumerate(rows):
        yield f'EdgeTails batch {b} charges {row}.'


def check():
    rows = batches()
    table = '[\n' + ',\n'.join('    ' + ', '.join(map(str, rows[i:i+4]))
                               for i in range(0, len(rows), 4)) + ']'
    assert table in (HERE / 'HasseEdgeTailData.lean').read_text()
    totals = list(map(sum, zip(*rows)))
    assert totals == [7776, 1999517823491, 10107, 2074, 203649, 77962725999390]
    paired, valuations, singles, prefix, charges, fields = totals
    known = paired*322*N - valuations + charges
    assert known == 149623119873982 and singles*N - prefix == 612032081495
    assert known + 37278589560845 == 186901709434827
    low = 2961841881949 + known
    high = low + fields
    assert (low, high) == (152584961755931, 230547687755321)
    print('Matched all 256 nonlinear batches.', totals)
    jobs = collect()
    assert sum(hi-lo+1 for _, lo, hi in jobs) == 603736009916
    widths = [at(p, hi).bit_length() for p, _, hi in jobs]
    assert min(widths) == 52 and max(widths) == 218
    assert sum((hi-lo+1)*at(p, hi).bit_length()*copies
               for (p, lo, hi), copies in jobs.items()) == fields
    print('Matched 9,970 normalized polynomial ranges and field widths from 52 to 218.')
    saved = json.loads((HERE / 'clock-predictions.json').read_text())
    for row, k, c, d in zip(saved['one_edge'], (2472, 3468, 3470, 3472),
                            (3, 12, 60, 360), (15, 15, 15, 16), strict=True):
        assert sum(p[0] < p[1] for p in permutations(range(row['n']))) == c
        for clock in ('paired', 'adaptive'):
            base = int(row[clock]) - 189863551316776
            assert 2**(k-1) < base + 1575950823675 and base + 505880214399675 <= 2**k
            assert (base+low)//10**d == int(row[clock])//10**d == (base+high)//10**d
            assert (base+low)//10**(d-1) != (base+high)//10**(d-1)
        assert f"EdgeReplay {row['n']-3} {k} {c}" in (HERE / 'HasseEdgeReplay.lean').read_text()
    print('Matched four one-edge counts, eight first doubling budgets and eight prefixes.')
    return rows


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true', help='recompute every positive tail')
    parser.add_argument('--gmp', action='store_true', help='use existing system Linux libgmp')
    parser.add_argument('--processes', type=int, default=1)
    args = parser.parse_args()
    if args.processes <= 0:
        parser.error('--processes must be positive')
    check()
    print(*packed_predictions(), sep='\n')
    if args.full:
        full(args.processes, args.gmp)
