"""Root separation and nonblank trace bounds. Run with python3 -B.

Measure the five counts directly on sets and the padded tree. On selected
hosts also run the earlier selectors after relabelling by the supplied order.
The large numerical thresholds use integer arithmetic only.
"""
from collections import Counter
from itertools import permutations, product
from random import Random

from check_archive import c
from check_postorder import exact
from check_prune import masks, scan
from check_rediscover import select
from check_resident import issues
from check_selector_tape import tree
from check_shores import rank
from check_trace import degree


def signatures(rows):
    out = list(map(frozenset, rows))
    inc = [frozenset(x for x, row in enumerate(out) if y in row) for y in range(len(rows))]
    return out, inc


def measure(raw, order, weights, stats, replay):
    n = len(raw)
    kept = scan(raw, masks(raw, weights))[0]
    out, inc = signatures(raw)
    closed = [row | {x} for x, row in enumerate(out)]
    mixed = [row+([x] if any(closed[x] == closed[y] for y in row) else [])
             for x, row in enumerate(raw)]
    left, right = signatures(mixed)
    opened = signatures(kept)
    i = 0
    for xs, ys in zip(inc, out, strict=True):
        l, j = len({left[x] for x in xs}), len({right[y] for y in ys})
        i += l*j+len(xs)*j+len(ys)*l
    u = (n+1)*len(set(opened[0]))*len(set(opened[1]))
    v = (n+1)*len(set(left))*len(set(right))
    w = sum(len(xs)*len(ys) for xs, ys in zip(*opened, strict=True))
    mass = exact(tree(kept, order, c(n)), len(weights))[-1]
    if replay:
        index = {x: a for a, x in enumerate(order)}
        graph = [[index[y] for y in raw[x]] for x in order]
        rows = [[row[x] for x in order] for row in weights]
        assert issues(graph) == i
        assert select(graph, rows, Counter())[1] == (u, v, w, mass)
        stats['replayed'] += 1
    return (i, u, v, w, mass), kept, mixed


def cuts(raw, kept, order, height, stats):
    """Track directed ranks before pruning and both local alphabets."""
    if not height:
        assert len(order) <= 1
        return 0
    a, b = order[:len(order)//2], order[len(order)//2:]
    d = q = 0
    letters, filtered = {frozenset()}, {frozenset()}
    for s, t in ((a, b), (b, a)):
        family = {frozenset(raw[x]).intersection(t) for x in s}
        reduced = {frozenset(kept[x]).intersection(t) for x in s}
        r = rank(family, t)
        active = sum(bool(row) for row in family)
        assert active <= (1 << r)-1
        assert sum(bool(row) for row in reduced) <= 3*active
        d, q = max(d, r), max(q, active)
        letters.update(family)
        filtered.update(reduced)
        stats.update(directed_cuts=1, nonblank_cuts=r > 0,
                     sharp_rank=r > 0 and active == (1 << r)-1)
    assert len(letters) <= 2*q+1
    assert len(filtered) <= 3*len(letters)-2 <= 6*q+1
    stats.update(grew=len(filtered) > len(letters), seven=len(filtered) == 7 and d == 1)
    return max(d, *(cuts(raw, kept, t, height-1, stats) for t in (a, b)))


def check(raw, order, weights, stats, replay=False):
    n, k, e = len(raw), len(weights), sum(map(len, raw))
    h = c(n)
    sides = (order[:n//2], order[n//2:])
    assert all(y in side for side in sides for x in side for y in raw[x])

    def pad(rows, side):
        return [row if x in side else [] for x, row in enumerate(rows)]

    full, kept, mixed = measure(raw, order, weights, stats, replay)
    stats.update(hosts=1, directed=any(x not in raw[y] for x, row in enumerate(raw) for y in row),
                 repeated=e > sum(len(set(row)) for row in raw), marked=mixed != raw,
                 pruned=kept != raw, partial=kept != raw and any(kept),
                 negative=any(x < 0 for row in weights for x in row),
                 zeros=any(0 in row for row in weights))
    children, units, ranks = [], 0, []
    for side in sides:
        part = pad(raw, side)
        nums, graph, labels = measure(part, order, weights, stats, replay)
        assert graph == pad(kept, side)
        assert labels == pad(mixed, side)
        for name, a, b in zip('IUVWR', nums, full, strict=True):
            assert a <= b
            stats['strict_'+name] += a < b
        children.append(nums)
        units += n+1+sum(map(len, part))+min(nums)
        if h:
            ranks.append(cuts(raw, kept, side, h-1, stats))
    old = n+1+e+min(full)
    assert units+e <= 2*old
    stats.update(tight=units+e == 2*old, positive=min(full) > 0,
                 extra=sum(map(min, children)) > min(full))
    for j in (0, 3):
        assert children[0][j]+children[1][j] == full[j]
    assert children[0][-1]+children[1][-1] == full[-1]+(1 << h)
    if h:
        stats['directed_cuts'] += 2  # Both root rectangles were checked empty.
        q = (1 << ranks[1])-1
        cap = (1 << (h-1))*(1+(6*q+1)**degree(k))
        assert children[1][-1] <= cap
        stats.update(padded_bounds=1, live_right=ranks[1] > 0)
        if pad(raw, sides[1]) == pad(kept, sides[1]):
            tight = (1 << (h-1))*(1+(2*q+1)**degree(k))
            assert children[1][-1] <= tight <= cap
            stats.update(unchanged=1, sharp_unchanged=q > 0 and children[1][-1] == tight)
    return full, children


def supports(stats, rng):
    for n in range(7):
        order = rng.sample(range(n), n)
        arcs = [xy for side in (order[:n//2], order[n//2:]) for xy in permutations(side, 2)]
        for key in range(1 << len(arcs)):
            raw = [[] for _ in order]
            for j, (x, y) in enumerate(arcs):
                if key >> j & 1:
                    raw[x].extend([y]*(1+j % 3))
            for row in raw:
                rng.shuffle(row)
            weights = [[rng.choice((-2, 0, 1, 3)) for _ in order] for _ in range(3+key % 3)]
            check(raw, order, weights, stats, replay=key % 64 == 0)
            stats['exhaustive'] += 1
    for n, p, _ in product(range(7, 18), range(1, 5), range(6)):
        order = rng.sample(range(n), n)
        raw = [[] for _ in order]
        for side in (order[:n//2], order[n//2:]):
            for x, y in permutations(side, 2):
                if rng.randrange(3):
                    raw[x].extend([y]*rng.randint(1, 3))
        weights = [[rng.choice((-3, -1, 0, 0, 2)) for _ in order] for _ in range(2+p)]
        check(raw, order, weights, stats, replay=True)
        stats['random'] += 1


def examples(stats):
    # A rank-one cut with three nonempty restrictions in both directions.
    n = 12
    raw = [[] for _ in range(6)]+[list(range(9, 12))]*3+[list(range(6, 9))]*3
    ends, mid = [1, 0, -1]*4, [0, 2, -2]*4
    check(raw, list(range(n)), [ends, ends, mid, mid, mid], stats, replay=True)
    assert stats['seven']

    # Four consecutive nonblank splits attain the unpruned exponent 14.
    n = 128
    raw = [[] for _ in range(n//2)]
    for x in range(n//2, n):
        raw.append([y for y in range(n//2, n) if x//4 % 2 != y//4 % 2 and
                    (x//8 <= y//8 if x//4 % 2 == 0 else x//8 >= y//8)])
    _, children = check(raw, list(range(n)), [[1]*n]*5, stats, replay=True)
    assert children[1][-1] == n//2*(1+3**14)

    # Each padded rectangle gains a blank class, so the two minima can
    # sum to more than the original minimum even with a blank root.
    n = 64
    raw = [[y for y in range(n) if (x//16 ^ 1) == y//16] for x in range(n)]
    full, children = check(raw, list(range(n)), [[1]*n]*3, stats, replay=True)
    assert min(full) == 1040 and list(map(min, children)) == [585, 585]


def thresholds():
    stats = Counter()
    assert degree(5) == 14
    for base, threshold in ((3, 32), (7, 512)):
        for height, power, extra in product(range(1, 34), range(1, 33), (0, 1, 19)):
            n, r = 1 << height, 1 << power
            e = n*(6*r**3+1)+extra
            upper = 3*n+2+3*e+n//2*(1+base**14)
            if r >= threshold:
                assert upper <= e*r
                stats['covered_'+str(base)] += 1
            if r == threshold//2 and not extra:
                assert upper > e*r
                stats['below_'+str(base)] += 1
            stats['checks'] += 1
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    counts = Counter()
    supports(counts, Random(182871))
    examples(counts)
    assert all(counts['strict_'+name] for name in 'IUVWR')
    print('padded sides', dict(counts))
    print('arithmetic', dict(thresholds()))
