"""Four-way choice, directed masks on a symmetric cut and two block families.

Run with python3 -B. The arithmetic grids construct only their smallest hosts.
"""
from collections import Counter
from itertools import combinations, permutations, product
from random import Random

from check_archive import c
from check_choice import choose
from check_fusion import volume
from check_joint import literal
from check_local import visit
from check_prune import masks, verify
from check_rank_scale import scale
from check_shores import rank
from check_trace import bound
from check_twins import TwinSchedule, augment, automatic, compare


def select(raw, weights, stats):
    n = len(raw)
    graph, walk, w, mass, base = choose(raw, tuple(range(n)), weights, Counter())
    data = augment(graph, [False]*n)
    left, right = automatic(data, Counter())
    u = (n+1)*len(set(left))*len(set(right))
    v = volume(raw)
    score = min(w, mass)
    if u <= min(v, score):
        route = 'open'
    elif v <= score:
        route = 'mixed'
    else:
        route = 'walk' if walk else 'keyed'
    counts = u, v, w, mass
    best = min(counts)
    assert route == ('open', 'mixed', 'walk', 'keyed')[counts.index(best)]
    assert n+1+sum(map(len, raw))+best <= base
    stats.update([route])
    stats.update(ties=counts.count(best) > 1, strict_improvements=u < min(v, score))
    return route, counts, graph, data, left, right


def profiles(stats):
    """All directed supports through order four. Compare every signed coordinate."""
    rng = Random(850182)
    for n in range(5):
        edges = list(permutations(range(n), 2))
        for key in range(1 << len(edges)):
            raw = [[] for _ in range(n)]
            for i, (x, y) in enumerate(edges):
                if key >> i & 1:
                    raw[x].extend([y]*(1+i % 3))
            weights = [[rng.choice((-2, 0, 1, 3)) for _ in raw] for _ in range(max(n, 3))]
            graph = select(raw, weights, stats)[2]
            total, pins = literal(raw, range(n), weights)
            assert (total, pins) == literal(graph, range(n), weights)
            stats.update(supports=1, entries=n*len(weights), negative=sum(x < 0 for x in pins.values()))

    # Check the two rectangle writers and the walk template with signed weights.
    for expected in ('mixed', 'walk', 'open', 'tie'):
        n = 8
        raw = [[y for y in reversed(range(n)) if x != y] for x in range(n)]
        sites = [set(range(n))]*5
        if expected == 'walk':
            sites = [{0}, {1}]+[{2, 3, 4}]*3
        if expected in ('open', 'tie'):
            raw = [[y for y in range(n) if x//4 != y//4] for x in range(n)]
            if expected == 'open':
                raw[0].extend([1, 1])
                raw[1].append(0)
                sites = [set(range(4))]*2+[set(range(4, 8))]*3
        weights = [[(-1 if i == 0 else 1)*(1+x % 2) if x in s else 0 for x in range(n)]
                   for i, s in enumerate(sites)]
        route, (u, v, w, mass), graph, data, left, right = select(raw, weights, stats)
        if expected == 'tie':
            assert route == 'open' and u == v < min(w, mass)
        else:
            assert route == expected
        if expected == 'open':
            assert u < min(v, w, mass)
        total, pins = literal(raw, range(n), weights)
        assert total < 0 and (total, pins) == literal(graph, range(n), weights)
        work = Counter()
        if route == 'walk':
            verify(graph, weights, range(n), (total, pins), work)
        else:
            if route == 'mixed':
                data = augment(raw, [True]*n)
                left, right = automatic(data, Counter())
                assert v == n+1
            plan = TwinSchedule(data, left, right, 3, work)
            compare(plan, weights, (2, 17, 257, 65537), total, pins, work)
        stats.update(writers=1, writer_entries=n*5, entries=n*5, negative=sum(x < 0 for x in pins.values()))


def crossing(stats):
    """Disjoint blocks on the cut and arbitrary extra edges rejected by both masks."""
    rng = Random(182850)
    for r, p, trial in product(range(1, 6), range(3, 6), range(12)):
        width = p+1 if trial == 0 else rng.randrange(p, p+4)
        half = r*width+1
        n = 2*half
        raw = [[] for _ in range(n)]
        for x in range(half-1):
            start = half+(x//width)*width
            for y in range(start, start+width):
                raw[x].extend([y]*(1+rng.randrange(3)))
                raw[y].append(x)
        active = [x for x in range(n) if x % half < half-1]
        if trial == 0:
            src = dst = {x for x in active if x % half % width in (0, p)}
            mid = {x for x in active if x % half % width}
        else:
            src, mid, dst = [{x for x in active if rng.randrange(2)} for _ in range(3)]
        for start in (0, half):
            for x, y in combinations(range(start, start+half), 2):
                if ((x in mid and y in src | dst) or (y in mid and x in src | dst)
                        or rng.randrange(6)):
                    continue
                raw[x].append(y)
                raw[y].extend([x, x])
                stats['internal_pairs'] += 1
        for row in raw:
            rng.shuffle(row)
        weights = [[int(x in s) for x in range(n)] for s in (src, dst, *([mid]*p))]
        assert masks(raw, weights) == (src, mid, dst)
        _, (u, _, _, _), graph, data, left, right = select(raw, weights, stats)
        assert all(x in raw[y] for x, row in enumerate(raw) for y in row)
        assert all(x//half != y//half for x, row in enumerate(graph) for y in row)
        alphabet = {frozenset()}
        for a, b in ((0, half), (half, 0)):
            columns = range(b, b+half)
            family = {frozenset(raw[x]).intersection(columns) for x in range(a, a+half)}
            assert all(s.isdisjoint(t) for s, t in combinations(family, 2))
            assert rank(family, columns) == r and len(family) == r+1
            alphabet.update(family)
        assert len(alphabet) == 2*r+1
        bound = 3*len(alphabet)-2
        for reps, rows, end in ((left, data[1], dst), (right, data[2], src)):
            restrictions = {row & keep for row in alphabet for keep in (mid, end, mid | end)}
            assert set(map(frozenset, rows)) <= restrictions
            assert len(set(reps)) <= len(restrictions) <= bound <= 13*r
            if trial == 0:
                assert len(set(reps)) == bound
                stats['sharp_sides'] += 1
        assert u <= (n+1)*bound**2 <= 49*(n+1)*r*r <= 49*(n+1)*scale(r, p)
        stats.update(cuts=1, directed=data[1] != data[2], unequal=len(set(left)) != len(set(right)))


def trace_covers(stats):
    """All 3 by 4 cuts plus a disjoint 2 by 2 cut. Test arbitrary directed masks."""
    rng = Random(182852)
    for key in range(1 << 12):
        n = 11
        raw = [[] for _ in range(n)]
        for i, (x, y) in enumerate(product(range(3), range(3, 7))):
            if key >> i & 1:
                raw[x].append(y)
                raw[y].append(x)
        for x in (7, 8):
            for y in (9, 10):
                raw[x].append(y)
                raw[y].append(x)
        pool, price, ranks, dims = {frozenset()}, 0, [], []
        for a, b in ((range(3), range(3, 7)), (range(7, 9), range(9, 11))):
            for s, t in ((a, b), (b, a)):
                rows = {frozenset(raw[x]).intersection(t) for x in s}
                pool.update(rows)
                r = rank(rows, t)
                v = max(d for d in range(len(t)+1) for subset in combinations(t, d)
                        if len({row.intersection(subset) for row in rows}) == 1 << d)
                price += bound(r, v)
                assert len(rows) <= bound(r, v)
                if all(x.isdisjoint(y) for x, y in combinations(rows, 2)):
                    reps = [x for x in rows if x]
                    cols = [min(x) for x in reps]
                    assert all((y in row) == (i == j) for i, row in enumerate(reps)
                               for j, y in enumerate(cols))
                    assert len(cols) <= r and v <= 1
                    stats['minors'] += 1
                ranks.append(r)
                dims.append(v)
        assert len(pool) <= price+1
        src, mid, dst = [{i for i in range(n) if rng.randrange(2)} for _ in range(3)]

        def prune(x, y):
            return (x in src and y in mid) or (x in mid and y in dst)

        out = [frozenset(y for y in row if prune(x, y)) for x, row in enumerate(raw)]
        inc = [frozenset(y for y in row if prune(y, x)) for x, row in enumerate(raw)]
        for rows, end in ((out, dst), (inc, src)):
            assert set(rows) <= {x & mask for x in pool for mask in (mid, end, mid | end)}
            assert len(set(rows)) <= 3*len(pool)-2
        r, v = max(ranks), max(dims)
        p = next(p for p in range(3, 10) if 10*v+p//2 <= 5*p)
        factor = (price+r**v-1)//(r**v)
        assert len(set(out))*len(set(inc)) <= (3*factor+1)**2*scale(r, p)
        stats.update(covers=1, rectangles=4, dimension_two=v == 2,
                     mixed_dimensions=len(set(dims)) > 1)


def families(stats):
    """The matching of Section 290 disappears. Dense small blocks survive."""
    for r, p in product(range(1, 33), range(3, 15)):
        b = 2*r+1
        s = 2*b**p
        n = 4*r*s
        e = n//2*(s+1)
        q = e*r+(n+1)*scale(r, p)
        u, v = (n+1)*b**2, (n+1)*(r*s+2*r)**2
        w, mass = n//2*s**2, (1 << c(n))*b**(2+p)
        assert u <= q <= r*q < mass < w < v
        stats['bypasses'] += 1
        if n > 512:
            continue
        raw = [[] for _ in range(n)]
        for x in range(r*s):
            start = n//2+(x//s)*s
            for y in range(start, start+s):
                raw[x].append(y)
                raw[y].append(x)
        for start in (r*s, 3*r*s):
            for x in range(start, start+r*s):
                raw[x].append(x ^ 1)
        assert sum(map(len, raw)) == e
        assert visit(raw, tuple(range(n)), c(n), p+2, Counter())[3] == r
        route, counts, graph = select(raw, [[1]*n]*(p+2), stats)[:3]
        assert route == 'open' and counts == (u, v, w, mass)
        assert graph == [row if len(row) == s else [] for row in raw]
        stats['built_bypasses'] += 1

    # In the second family a blank root separates the two types of components.
    for j in range(1, 33):
        r = 1 << j
        s = 8*r**3
        n = 4*r*s
        e = n//2*(s+4)
        q = e*r+(n+1)*scale(r, 3)
        u = v = (n+1)*(2*r+n//8)**2
        w = n//2*(s**2+16)
        mass = n//2*((2*r+1)**5+3**5)
        assert e <= 5*n*r**3 and r*q <= 7*n*r**5 < 16*n*r**5 <= mass < w < u
        stats['gaps'] += 1
        if j > 1:
            continue
        raw = [[] for _ in range(n)]
        for x in range(r*s):
            start = r*s+(x//s)*s
            for y in range(start, start+s):
                raw[x].append(y)
                raw[y].append(x)
        for x in range(n//2, n):
            start = (x ^ 4)//4*4
            raw[x] = list(range(start, start+4))
        assert sum(map(len, raw)) == e
        assert visit(raw, tuple(range(n)), c(n), 5, Counter())[3] == r
        route, counts, graph = select(raw, [[1]*n]*5, stats)[:3]
        assert route == 'keyed' and counts == (u, v, w, mass) and graph == raw
        stats['built_gaps'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    totals = Counter()
    profiles(totals)
    crossing(totals)
    trace_covers(totals)
    families(totals)
    assert all(totals[key] for key in ('open', 'mixed', 'walk', 'keyed', 'directed', 'unequal'))
    print('rediscovered classes', dict(totals))
