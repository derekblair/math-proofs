"""Split at one shared vertex and add signed profiles. Run with python3 -B.

Use literal injections for the small cases. The six connected examples
measure the two five-way coefficients, without enumerating injections.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random

from check_component import census, components
from check_direct import adc, before
from check_islands import stairs
from check_joint import literal
from check_peel import hosts, ranks
from check_rank_scale import scale
from check_sides import measure


def closed(raw, u, f):
    return all(x == u or y == u or f[x] == f[y]
               for x, row in enumerate(raw) for y in row)


def split(raw, u, f):
    parts = [[[y for y in row if f[y if x == u else x] == b]
              for x, row in enumerate(raw)] for b in (False, True)]
    for row, left, right in zip(raw, *parts, strict=True):
        assert Counter(row) == Counter(left)+Counter(right)
    return parts


@lru_cache(4096)
def merge(b, x, y):
    bias = 1 << b
    a = adc(b+1, x+bias, y+bias)
    # The extra carry is discarded after subtracting a single bias.
    mod = 1 << (b+2)
    word = adc(b+2, a, mod-1-bias, 1)-mod
    assert 0 <= word < 2*bias and word-bias == x+y
    return word-bias


def arithmetic(stats):
    for b in range(8):
        bias = 1 << b
        for x, y in product(range(-bias, bias), repeat=2):
            if -bias <= x+y < bias:
                assert merge(b, x, y) == x+y
                stats['pairs'] += 1
                stats['cancellation'] += bool(x and x+y == 0)


def profiles(raw, weights, order, tests, stats):
    n, k = len(raw), len(weights)
    bound = max([1]+[abs(x) for row in weights for x in row])
    radius = (n*bound)**k
    total, expected = literal(raw, order, weights)
    known = {}
    stats.update(hosts=1, repeated=any(len(set(row)) < len(row) for row in raw))
    for u, f in tests:
        stats['tests'] += 1
        if not closed(raw, u, f):
            continue
        left, right = split(raw, u, f)
        stats.update(closed=1, live=any(left) and any(right))
        answers = []
        for g in (left, right):
            key = tuple(map(tuple, g))
            if key not in known:
                known[key] = literal(g, order, weights)
            answers.append(known[key])
        (s, a), (t, b) = answers
        assert s+t == total
        for pin in product(range(k), range(n)):
            x, y, z = a[pin], b[pin], expected[pin]
            assert max(abs(x), abs(y), abs(z)) <= radius
            assert merge(radius.bit_length(), x, y) == z
            assert pin[1] == u or (y if not f[pin[1]] else x) == 0
            stats['pins'] += 1
            stats['negative'] += z < 0
            stats['shared'] += pin[1] == u
            stats['both'] += bool(x and y)
            stats['cancel'] += bool(x and not z)


def grid(stats):
    rng = Random(182901)
    for m, symmetric in ((4, False), (5, True)):
        for raw in hosts(m, symmetric, rng):
            n = len(raw)
            tests = product(range(n), product((False, True), repeat=n))
            weights = [[rng.choice((-2, 0, 1, 3)) for _ in raw] for _ in range(4)]
            profiles(raw, weights, rng.sample(range(n), n), tests, stats)
    assert stats['negative'] and stats['live'] and stats['closed'] < stats['tests']


def signed(stats):
    rng = Random(182902)
    # Two complete halves meeting at zero. Opposite weights on the second
    # endpoint cancel the contribution pinned at the first endpoint zero.
    for i in range(25):
        n = 9
        order = rng.sample(range(n), n)
        u = order[0]
        f = [order.index(x) > 4 for x in range(n)]
        raw = [[] for _ in order]
        for x in range(n):
            for y in range(x+1, n):
                if x != u and y != u and f[x] != f[y]:
                    continue
                if not i or rng.randrange(4):
                    raw[x].extend([y]*rng.randint(1, 3))
                    if i % 2 == 0 or rng.randrange(2):
                        raw[y].extend([x]*rng.randint(1, 3))
        for row in raw:
            rng.shuffle(row)
        weights = [[rng.choice((-2, -1, 0, 1, 3)) for _ in raw] for _ in range(5)]
        if not i:
            weights = [[1]*n, [1-2*int(z) for z in f]]+[[1]*n]*3
        profiles(raw, weights, order, [(u, f)], stats)
        symmetric = all(x in raw[y] for x, row in enumerate(raw) for y in row)
        stats['symmetric' if symmetric else 'directed'] += 1
    assert stats['cancel'] and stats['directed'] and stats['negative']


def failures():
    for raw, f, p in (([[1], [2], []], (0, 0, 1), 1),
                      ([[1, 2], [3], [3], []], (0, 0, 0, 1), 2)):
        assert closed(raw, 1, f) == (p == 1)
        n = len(raw)
        totals = [literal(g, range(n), [[1]*n]*(p+2))[0] for g in (raw, *split(raw, 1, f))]
        assert totals == [p, 0, 0]
    print('missing hypotheses', 'one path loses 1, unclosed split loses 2')


def universal(stats):
    for r, t in product((2, 4), (2, 4, 8)):
        s, n = 4*t, 16*r*t
        h = n//2
        part = [x//(s//2) % 2 if x < n//4 else 2 for x in range(h)]
        raw = [[y for y in range(h) if x//s % r == y//s % r and part[x] != part[y]]
               for x in range(h)]
        for start in range(h, n, 2*s):
            raw.extend([start+y for y in row] for row in stairs(s))
        for x in range(1, n):
            if x not in raw[0]:
                raw[x].append(0)
                raw[0].append(x)
        order = [x for j in (0, 2, 1, 3) for x in range(j*n//4, (j+1)*n//4)]
        f = [x >= h for x in range(n)]
        assert closed(raw, 0, f)
        left, right = split(raw, 0, f)
        d = max(len({frozenset(left[y]) for y in row}) for row in left[1:])
        assert d == 3 and len(left[0]) == h-1 and max(ranks(right, order)) == 1
        whole, a, b = [measure(g, order, [[1]*n]*5, stats, False)[0] for g in (raw, left, right)]
        e = sum(map(len, raw))
        old = n+1+e+min(whole)
        new = 2*(n+1)+e+min(a)+min(b)
        assert a[0] <= 3*d*sum(map(len, left))+3*(h-1)**2
        assert new < old
        # Run the actual proposal, including the strict split test.
        hubs = [x for x, row in enumerate(raw) if len(set(row)) == n-1]
        assert hubs == [0]
        erased = [[y for y in row if x and y] for x, row in enumerate(raw)]
        names = components(erased, Counter())
        issues, arcs = census(erased, names)
        chosen = [issues[i] > 6*arcs[i] for i in names]
        assert chosen == (f if t >= 4 else [False]*n)
        assert closed(raw, 0, chosen)
        for start in range(h, n, 2*s):
            i = names[start]
            assert arcs[i] == 16*t*(t+1)
            assert issues[i] == 72*sum(j*j for j in range(1, t+1))
        pa, pb = split(raw, 0, chosen)
        ma, mb = [measure(g, order, [[1]*n]*5, stats, False)[0] for g in (pa, pb)]
        bid = n+1+min(ma)+min(mb)
        win = before(2+3*n.bit_length(), bid, min(whole))
        assert win == (t >= 4)
        best = n+1+e+min(bid, min(whole))
        assert best == (new if win else old)
        stats.update(found=win, retained=not win, selected=best)
        stats.update(hosts=1, vertices=n, before=old, after=new)
        print('hub', r, t, n, old, new, best)
        # A second universal row blocks every punctured split.
        for x in range(n):
            if x != 1 and x not in raw[1]:
                raw[1].append(x)
                raw[x].append(1)
        assert [x for x, row in enumerate(raw) if len(set(row)) == n-1] == [0, 1]
        assert max(ranks(raw, order)) <= r+2
        for u in (0, 1):
            erased = [[y for y in row if y != u] if x != u else []
                      for x, row in enumerate(raw)]
            names = components(erased, Counter())
            issues, arcs = census(erased, names)
            for j in range(n.bit_length()+1):
                flags = [issues[i] > (3 << j)*arcs[i] for i in names]
                parts = split(raw, u, flags)
                assert raw in parts and [list() for _ in raw] in parts
                stats['blocked'] += 1
    for power in range(20, 65):
        r = 1 << power
        n = 32*r**4
        e = n*(7*r**3+1)+2*(n-1-12*r**3)
        assert n*7*r**3 <= e <= 8*n*r**3
        assert 3*n*n <= 14*e*r and n*19**14 <= e
        t = 2*r**3
        assert 12*t*(t+1)*(2*t+1) > 6*16*t*(t+1)
        units = 2*(n+1)+e+9*e+3*n*n+n*19**14
        assert units <= 15*e*r
        q = e*(r+1)+(n+1)*scale(r+1, 3)
        assert 3*(n//2-1)**2 <= 4*q and 7**14 <= scale(r+1, 3)
        stats['bounds'] += 1
        if power >= 33:
            assert r*units < 4*(16*n*r**5+1)*2
            stats['gaps'] += 1
        if power >= 40:
            e2 = e+2*(n-2-12*r**3)
            assert e2 <= 8*n*r**3 and 7**14 < r
            q2 = e2*(r+2)+(n+1)*scale(r+2, 3)
            assert (r+2)*q2 <= 15*n*r**5 < 16*n*r**5
            stats['double'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    failures()
    for test in (arithmetic, grid, signed, universal):
        counts = Counter()
        test(counts)
        print(test.__name__, dict(counts))
