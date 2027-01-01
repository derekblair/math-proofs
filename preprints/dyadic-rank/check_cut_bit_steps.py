"""Word steps of the original-host computation. Run with python3 -B.

The joined computation of check_cut_uniform runs with three instrumented
parts. The two-buffer merge sort reports its passes. Every batch reports
its candidates, hits, heap words and pool. Every directed cut reports its
shore interval and rational rank. Check the claims of Sections 581-585
and 594 that have Lean statements: merge passes below the ceiling of the
base-two logarithm (StoredBitSort), keys below the square of the order
(StoredBitKeys), batch words and one merge level of candidates and hits
(StoredBitBatches), the depth of the split tree (StoredBitFrames), the
prefix layout (StoredBitPrefix), and the reserve with its explicit rate
and with the constant (StoredBitRate, StoredBitReserve). The reverse
access count of StoredBitRecords is asserted inside Trace.reverse.
"""
from collections import Counter
from math import factorial
from random import Random
from unittest.mock import patch

import check_cut_uniform as uniform
import check_cut_uniform_pivot as pivot
from check_cut_bank_acquire import encode
from check_cut_pivot import rank
from check_rank_scale import scale
from check_tiled import coefficients

GRID = 1940506
STATE = {}


def counted_sort(m, a, size):
    """The merge sort of check_cut_uniform_pivot with pass accounting."""
    steps = STATE['steps']
    steps['sorts'] += 1
    if size < 2:
        return a
    b, step, passes = m.reserve(size), 1, 0
    while step < size:
        passes += 1
        for lo in range(0, size, 2 * step):
            mid, hi = min(size, lo + step), min(size, lo + 2 * step)
            i, j = lo, mid
            for pos in range(lo, hi):
                if j == hi or (i != mid and m[a + i] <= m[a + j]):
                    m[b + pos] = m[a + i]
                    i += 1
                else:
                    m[b + pos] = m[a + j]
                    j += 1
        step *= 2
        a, b = b, a
    # Each pass reads and writes the whole array: 2*size*passes moves.
    assert passes == (size - 1).bit_length() <= size.bit_length()
    assert 2 * size * passes <= 2 * size * size.bit_length()
    steps.update(passes=passes, keys=size, moves=2 * size * passes)
    return a


def counted_batch(g, pool, d, t, q, stats):
    """Record one batch, its heap words and its keys j*d + i."""
    m, base, n = g.m, g.m.top, g.n
    ids = [m[pool + i] for i in range(d)]
    assert d <= n and (n - 1) * d + (d - 1) < n * n
    hits = stats['hits']
    answer = STATE['batch'](g, pool, d, t, q, stats)
    used, hits = m.top - base, stats['hits'] - hits
    assert used <= 2 * hits + 2 * d * d + 4 * d
    assert answer[1] <= d
    selected = [m[answer[0] + i] for i in range(answer[1])]
    assert len(set(selected)) == answer[1] and set(selected) <= set(ids)
    STATE['records'].append(dict(ids=ids, d=d, hits=hits, words=used, rank=answer[1],
                                 selected=selected))
    STATE['steps'].update(batches=1, words=used, hits=hits, cubes=d ** 3, candidates=d)
    return answer


def replay(records, lo, hi, depth, tree):
    """Rebuild the split tree of one shore from the recorded batches."""
    if hi == lo + 1:
        rec = next(records)
        assert rec['d'] == 1 and rec['ids'] == [lo]
    else:
        mid = (lo + hi) // 2
        left = replay(records, lo, mid, depth + 1, tree)
        right = replay(records, mid, hi, depth + 1, tree)
        rec = next(records)
        a, b = left['rank'], right['rank']
        assert rec['d'] == a + b
        assert rec['ids'] == left['selected'] + right['selected']
    tree.append((depth, lo, hi, rec))
    return dict(ids=rec['ids'], rank=rec['rank'], selected=rec['selected'])


def counted_factor(g, s, t, q, stats):
    """Record the directed cut, then check its merge levels."""
    before = len(STATE['records'])
    # A leaf offers one candidate even at rank zero; the bound r is at least one.
    rational = max(1, rank([list(g.row(x)) for x in s], list(t)))
    answer = STATE['factor'](g, s, t, q, stats)
    records = iter(STATE['records'][before:])
    tree = []
    root = replay(records, s.start, s.stop, 0, tree)
    final = next(records)
    assert final['ids'] == root['selected'] and final['d'] == root['rank']
    try:
        next(records)
        raise AssertionError('extra batch')
    except StopIteration:
        pass
    height = max(depth for depth, _, _, _ in tree)
    size = s.stop - s.start
    assert height <= max(0, size - 1).bit_length()
    level = STATE['halves'][(s.start, s.stop)]
    groups = {}
    for depth, lo, hi, rec in tree:
        assert rec['d'] <= 2 * rational
        assert all(lo <= x < hi for x in rec['ids'])
        groups.setdefault(depth, []).append(rec)
        STATE['levels'].setdefault((level, depth), []).append((rec, rational, lo, hi))
    for depth, group in sorted(groups.items()):
        pools = [x for rec in group for x in rec['ids']]
        assert len(set(pools)) == len(pools)
        assert sum(rec['d'] for rec in group) <= size
        assert sum(rec['d'] ** 3 for rec in group) <= 4 * rational * rational * size
        assert sum(rec['words'] for rec in group) <= \
            2 * sum(rec['hits'] for rec in group) + (4 * rational + 4) * size
    STATE['steps'].update(cuts=1, merge_levels=len(groups), height=height, ranks=rational)
    return answer


def counted_independent(g, t, p, blocks, weights, stats):
    """Check one traversal of the dyadic tree, then start a fresh one."""
    STATE['levels'] = {}
    answer = STATE['independent'](g, t, p, blocks, weights, stats)
    check_levels(g.n, STATE['e'])
    return answer


def check_levels(n, e):
    """At one tree depth and merge depth, the shores are disjoint halves
    of the depth's intervals, so they cover at most the order."""
    for (level, depth), group in sorted(STATE['levels'].items()):
        covers = {}
        for rec, rational, lo, hi in group:
            for x in range(lo, hi):
                assert x not in covers
                covers[x] = rational
        assert len(covers) <= n
        rational = max(1, max(covers.values()))
        assert sum(rec['d'] for rec, _, _, _ in group) <= n
        assert sum(rec['d'] ** 3 for rec, _, _, _ in group) <= 4 * rational * rational * n
        assert sum(rec['hits'] for rec, _, _, _ in group) <= e
        assert sum(rec['words'] for rec, _, _, _ in group) <= 2 * e + (4 * rational + 4) * n
        STATE['steps'].update(level_groups=1)


def halves(n):
    """The tree depth at which each interval serves as one shore."""
    table = {}

    def visit(lo, hi, depth):
        if hi - lo < 2:
            return
        mid = (lo + hi) // 2
        table[(lo, mid)] = depth + 1
        table[(mid, hi)] = depth + 1
        visit(lo, mid, depth + 1)
        visit(mid, hi, depth + 1)

    visit(0, n, 0)
    return table


def prefix(n, e):
    """The persistent prefix of Section 581 fits 2 + 3n + 3e words."""
    blocks = {'perm': (0, n), 'inv': (n, n), 'keys': (2 * n, e),
              'targets': (2 * n + e, e), 'bounds': (2 * n + 2 * e, n + 1),
              'null': (3 * n + 2 * e + 1, 1)}
    words = 3 * n + 2 * e + 2
    assert words <= 2 + 3 * n + 3 * e
    names = list(blocks)
    for i, a in enumerate(names):
        start, length = blocks[a]
        assert start + length <= words
        for b in names[i + 1:]:
            start2, length2 = blocks[b]
            assert start + length <= start2 or start2 + length2 <= start
    return words


def reserve(n, e, p, r, h):
    """Section 585 with the explicit rate and with the constant of 594."""
    H = h + 2
    Z = H * H * (2 * e + (4 * r + 4) * n) + 2 * h * n * r + 4 * h * n * p * H * r \
        + h * p * (10 * n * r + 18 * e * r) + n * (24 + 7 * p) + 6
    bodies = 2 * h * n * H ** p * scale(r, p) * (30 * (p + 1) + 2 * GRID)
    explicit = 2308 + 2 * (p + 2) * n + factorial(p) * (Z + bodies)
    quota = e * r + (n + 1) * scale(r, p)
    constant = 2308 + 2 * (p + 2) * n + factorial(p) * quota * 10 ** 7 * (p + 1) * H ** (p + 2)
    assert explicit <= constant
    return explicit, constant


def counted_budget(n, e, p, r):
    """Called by check_cut_uniform.run after each prime with the heap live."""
    h = max(0, n - 1).bit_length()
    explicit, constant = reserve(n, e, p, r, h)
    used = STATE['live'][-1].top - STATE['marks'][-1]
    assert used <= explicit, (n, e, p, r, used, explicit)
    STATE['steps'].update(primes=1, used=used, slack=explicit - used)
    STATE['steps']['peak'] = max(STATE['steps']['peak'], used)
    return constant


class Live(uniform.Trace):
    """Record the heap and the mark at the start of each prime pass."""

    def __init__(self, mem, q, tensor):
        super().__init__(mem, q, tensor)
        STATE['live'].append(mem)
        STATE['marks'].append(mem.top)


def check():
    rng, tensor, total = Random(182581), coefficients(), Counter()
    for n, p, raw in ((0, 3, []), (1, 3, [[]]), (4, 4, [[1], [3], [0], [2]]),
                      (5, 3, [[2, 3, 4, 2], [], [1, 1], [1], [1]]),
                      (5, 3, [[y for y in range(5) if y != x] for x in range(5)]),
                      (6, 4, [[1, 2, 3, 4, 4], [5], [5, 5], [5], [5], []]),
                      (8, 4, [[y for y in range(8) if x % 4 != y % 4] for x in range(8)])):
        seq = rng.sample(range(n), n)
        pairs = [(x, y) for x, row in enumerate(raw) for y in row]
        rng.shuffle(pairs)
        for x in seq:
            pairs.insert(rng.randrange(len(pairs) + 1), (n, x))
        rows = [[rng.randint(-2, 2) for _ in raw] for _ in range(p + 2)]
        if n == 5 and not raw[1]:
            rows = [[1] * n, [-1] * n, [0, 1, -2, 1, 1], [1, 0, 0, 2, 1], [1, 1, 2, -1, 1]]
        if n >= 6:
            pairs = [(n, x) for x in range(n)] + [(x, y) for x, row in enumerate(raw) for y in row]
            rows = [[1] * n, [-1] * n, [2] * n, [1] * n, [1] * n, [1] * n]
        e = sum(len(row) for row in raw)
        STATE.clear()
        STATE.update(steps=Counter(), records=[], levels={}, live=[], marks=[], e=e,
                     batch=pivot.batch, factor=pivot.factor, halves=halves(n),
                     independent=uniform.independent)
        STATE['steps'].update(prefix=prefix(n, e))
        with patch.object(pivot, 'sort', counted_sort), \
                patch.object(pivot, 'batch', counted_batch), \
                patch.object(uniform, 'factor', counted_factor), \
                patch.object(uniform, 'independent', counted_independent), \
                patch.object(uniform, 'Trace', Live), \
                patch.object(uniform, 'budget', counted_budget):
            uniform.run(n, p, 2, encode(n, 2, sum(rows, []), pairs), tensor, rng,
                        lambda *args: None, Counter())
        total.update(STATE['steps'])
        print('case', n, p, e, dict(sorted(STATE['steps'].items())), flush=True)
    assert total['batches'] and total['primes'] and total['level_groups'] and total['sorts']
    print('bit_steps', dict(sorted(total.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    from functools import lru_cache
    import check_cut_bank_reserve as reserve_module
    import check_cut_word_pivot as arithmetic
    with patch.object(reserve_module, 'adc', lru_cache(maxsize=262144)(reserve_module.adc)), \
            patch.object(arithmetic, 'adc', lru_cache(maxsize=262144)(arithmetic.adc)):
        check()
