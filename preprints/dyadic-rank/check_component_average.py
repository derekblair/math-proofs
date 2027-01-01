"""Common columns, component averages and dyadic budgets. Run with python3 -B.

Use exact rational elimination to choose a basis and test every exchange
with a common column. Compute VC dimensions from all shattered subsets.
Only the last grid uses large parameters without constructing the graph.
"""
from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

from check_component import census, check, components
from check_islands import separate
from check_peel import hosts
from check_peel_cover import cover
from check_rank_scale import scale
from check_shores import pivots
from check_sides import measure


def dimension(family, columns):
    for size in range(1, len(columns)+1):
        if not any(len({z.intersection(s) for z in family}) == 1 << size
                   for s in combinations(columns, size)):
            return size-1
    return len(columns)


def common(family, columns, x, stats):
    """Rotate x to the end so a common one need not itself be selected."""
    if not family:
        stats['empty'] += 1
        return 0, 0
    assert all(x in z for z in family)
    basis = pivots(family, [i for i in columns if i != x]+[x])
    r = len(basis)
    choices = 0
    for j in basis:
        keep = basis-{j}
        # Replacing j by x preserves rank iff j has nonzero coefficient.
        if len(pivots(family, sorted(keep | {x}))) == r:
            choices += 1
            assert len({z & keep for z in family}) == len(family)
    assert choices
    v = dimension(family, columns)
    coefficient = sum(comb(r-1, i) for i in range(v+1))
    assert len(family) <= coefficient <= 1 << (r-1)
    if v <= 1:
        assert len(family) <= r
    stats.update(common=1, absent=x not in basis, exchanges=choices,
                 tight=len(family) == coefficient, linear=v <= 1,
                 tight_linear=v <= 1 and len(family) == r)
    return r, v


def rectangles(stats):
    for m, n in product(range(1, 5), repeat=2):
        columns = range(n)
        rows = [frozenset(i for i in columns if key >> i & 1) for key in range(1 << n)]
        for matrix in product(rows, repeat=m):
            shared = frozenset.intersection(*matrix)
            if shared:
                stats['matrices'] += 1
                for x in shared:
                    common(set(matrix), columns, x, stats)
    assert stats['absent'] and stats['exchanges'] > stats['common']


def ceil_ratio(a, b):
    assert b or not a
    return (a+b-1)//b if b else 0


def data(raw, stats):
    n = len(raw)
    name = components(raw, Counter())
    tickets, arcs = census(raw, name)
    out = list(map(frozenset, raw))
    groups = {i: [x for x in range(n) if name[x] == i] for i in sorted(set(name))}
    degree, ranks, vc, caps = [], [], [], []
    for x, xs in enumerate(out):
        family = {out[y] for y in xs}
        r, v = common(family, range(n), x, stats)
        cap = min(len(xs), sum(comb(max(r-1, 0), i) for i in range(v+1)))
        assert len(family) <= cap
        degree.append(len(xs))
        ranks.append(r)
        vc.append(v)
        caps.append(cap)
    limits = {}
    for i, group in groups.items():
        cost = sum(caps[x]*degree[x] for x in group)
        assert tickets[i] <= 3*cost
        limits[i] = ceil_ratio(cost, arcs[i])
    return groups, tickets, arcs, degree, ranks, vc, limits


def tail(group, arcs, deg, ranks, vc, r):
    bad = [x for x in group if deg[x] > r and (ranks[x] > r or vc[x] > 1)]
    excess = sum((deg[x]-r)*deg[x] for x in bad)
    square = sum(deg[x]**2 for x in bad)
    return ceil_ratio(excess, arcs), ceil_ratio(square, arcs)


def graph_grid(stats):
    rng = Random(182900)
    for raw in hosts(5, True, rng):
        groups, tickets, arcs, deg, ranks, vc, limits = data(raw, stats)
        n, e = len(raw), sum(map(len, raw))
        order = rng.sample(range(n), n)
        weights = [[rng.choice((-2, 0, 1, 3)) for _ in raw] for _ in range(5)]
        best = check(raw, order, weights, Counter())[1]
        for mask in product((False, True), repeat=len(groups)):
            selected = [i for i, flag in zip(groups, mask, strict=True) if flag]
            first = {x for i in selected for x in groups[i]}
            _, rest = separate(raw, [x not in first for x in range(n)])
            d = max([1]+[limits[i] for i in selected])
            assert all(tickets[i] <= 3*d*arcs[i] for i in selected)
            residual = min(measure(rest, order, weights, Counter(), False)[0])
            l, _, a, _ = cover(rest, order, 5, 6, Counter())
            rounded = 1 << (d-1).bit_length()
            assert best <= 2*(n+1)+(1+3*rounded)*e+residual <= 2*(n+1)+6*d*e+a
            stats.update(colourings=1, below_peak=any(ranks[x] > d for x in first))
            for r in (1, 2, 3):
                t = square = 0
                for i in selected:
                    u, v = tail(groups[i], arcs[i], deg, ranks, vc, r)
                    assert tickets[i] <= 3*(r+u)*arcs[i] and u <= v
                    t, square = max(t, u), max(square, v)
                row = (n+1)*scale(r, 3)
                q = e*r+row
                for cutoff in (d, r+t):
                    c = ceil_ratio(cutoff, r)
                    assert best <= 2*(n+1)+6*c*e*r+residual <= (6*c+ceil_ratio(a, q))*q
                    if residual <= 2*row:
                        assert best <= 6*c*q
                        stats['row_checks'] += 1
                    stats['quotas'] += 1
                if all(ranks[x] <= r and vc[x] <= 1 for x in first) and (
                        1+6*((1 << l)-1))**14 <= scale(r, 3):
                    assert best <= (4 if r & (r-1) == 0 else 6)*q
                    stats['two_ranks'] += 1
                stats.update(exceptions=t > 0, saved=t < square)
        stats['hosts'] += 1
    assert stats['saved'] and stats['below_peak']


def arms(stats):
    # Attach k private paths of length two at vertex 0 of K_(2k,2k).
    for k in range(3, 25):
        m = 2*k
        raw = [list(range(m, 2*m)) for _ in range(m)]+[list(range(m)) for _ in range(m)]
        for _ in range(k):
            a = len(raw)
            raw[0].append(a)
            raw.extend([[0, a+1], [a]])
        groups, tickets, arcs, deg, ranks, vc, limits = data(raw, stats)
        i, = groups
        assert arcs[i] == 8*k**2+4*k and max(vc) == 1
        assert max(ranks) == ranks[0] == k+1 and sum(
            a*b for a, b in zip(deg, ranks, strict=True)) == 15*k**2+6*k
        assert limits[i] == 2 and tickets[i] <= 6*arcs[i]
        t, square = tail(groups[i], arcs[i], deg, ranks, vc, 2)
        if k == 5:
            assert (arcs[i], t, square) == (220, 1, 2)
            assert (deg[0]-2)*deg[0] == 195 < 220 < deg[0]**2 == 225
        stats.update(hosts=1, vertices=len(raw), saved=t < square)


def prices(stats):
    for d in (*range(1, 4097), *(2**i+j for i in range(13, 101) for j in (-1, 0, 1))):
        z = 1 << (d-1).bit_length()
        assert z//2 < d <= z and 1+3*z <= 6*d
        # Use the row allowance in full, at arbitrary raw repetition counts.
        for p in range(3, 7):
            n = 4*d+1
            e = n**3
            row = (n+1)*scale(d, p)
            bound = 2*(n+1)+(1+3*z)*e+2*row
            assert bound <= (4 if d == z else 6)*(e*d+row)
            stats['quotas'] += 1
        stats.update(thresholds=1, dyadic=d == z, above_five=1+3*z > 5*d)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for test in (rectangles, graph_grid, arms, prices):
        counts = Counter()
        test(counts)
        print(test.__name__, dict(counts))
