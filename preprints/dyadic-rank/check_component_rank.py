"""Component witnesses, rank budgets and the universal vertex. Run with python3 -B.

Small cases construct all raw arcs. Large cases test the integer inequalities
separately and do not infer numerical ranks from floating-point computations.
"""
from collections import Counter
from itertools import combinations, product
from random import Random

from check_archive import c
from check_component import census, check, components
from check_islands import separate, stairs
from check_peel import hosts, ranks
from check_peel_cover import cover
from check_rank_scale import scale
from check_selector_tape import tree
from check_shores import rank
from check_sides import measure


def local(raw, stats):
    out = list(map(frozenset, raw))
    for row in out:
        family = {out[y] for y in row}
        cols = set().union(*family)
        if all(len({(i in z, j in z) for z in family}) < 4 for i, j in combinations(cols, 2)):
            d = rank(family, sorted(cols))
            assert len(family) <= d+1
            stats.update(vc=1, sharp=len(family) == d+1)
        else:
            stats['excluded'] += 1
    return out


def certificates(stats):
    rng = Random(182893)
    for raw in hosts(5, True, rng):
        n = len(raw)
        out = local(raw, stats)
        name = components(raw, Counter())
        costs, arcs = census(raw, name)
        weights = [[rng.choice((-1, 1, 0)) for _ in raw] for _ in range(5)]
        order = rng.sample(range(n), n)
        best = check(raw, order, weights, Counter())[1]
        e, E = sum(map(len, raw)), sum(arcs.values())
        ids = sorted(set(name))
        for mask in product((False, True), repeat=len(ids)):
            choice = dict(zip(ids, mask, strict=True))
            f = [choice[x] for x in name]
            d = max([1]+[len({out[y] for y in row}) for row, b in zip(out, f, strict=True) if not b])
            assert all(costs[i] <= 3*d*arcs[i] for i in ids if not choice[i])
            _, residual = separate(raw, f)
            nums, kept, _ = measure(residual, order, weights, stats, False)
            a = cover(residual, order, 5, 6, Counter())[2]
            if residual == kept:
                a = cover(residual, order, 5, 2, Counter())[2]
                stats['unchanged'] += 1
            assert best <= 2*(n+1)+e+6*d*E+min(nums) <= 2*(n+1)+e+6*d*E+a
            for r in (1, 2, 3):
                q = e*r+(n+1)*scale(r, 3)
                coeff = 2+6*((d+r-1)//r)+(a+q-1)//q
                assert best <= coeff*q
                stats['quotas'] += 1
            stats.update(covers=1, degree=d > 1)
        stats['hosts'] += 1


def highest(node):
    if node is None:
        return 1
    a, l, r = node
    return max(a, highest(l), highest(r))


def universal(stats):
    for r, t in product((2, 4), (2, 4, 8)):
        s, n = 4*t, 16*r*t
        h = n//2
        group = [x//s % r for x in range(h)]
        part = [(x//(s//2)) % 2 if x < n//4 else 2 for x in range(h)]
        raw = [[y for y in range(h) if group[y] == group[x] and part[y] != part[x]]
               for x in range(h)]
        for a in range(h, n, 2*s):
            raw.extend([a+y for y in row] for row in stairs(s))
        order = [x for j in (0, 2, 1, 3) for x in range(j*n//4, (j+1)*n//4)]
        names = components(raw, Counter())
        costs, arcs = census(raw, names)
        assert all(costs[z] <= 6*arcs[z] for z in names[:h])
        assert max(len({frozenset(raw[y]) for y in row}) for row in raw[:h]) == 2
        assert max(ranks(raw, order)) == r
        original = sum(map(len, raw))
        extra = 2*(n-1-len(raw[0]))
        for x in range(1, n):
            if x not in raw[0]:
                raw[x].append(0)
                raw[0].append(x)
        assert sum(map(len, raw)) == original+extra
        assert max(ranks(raw, order)) == r+1
        letters, left, right = tree(raw, order, c(n))
        assert letters == 2*r+3 and max(highest(left), highest(right)) <= 5
        weights = [[1]*n]*5
        nums, kept, mixed = measure(raw, order, weights, stats, True)
        assert kept == raw == mixed
        assert nums[-1] >= n*letters**5 and nums[-1] <= n*5**14*r**5
        base, best, j, _ = check(raw, order, weights, Counter())
        assert j == -1 and best == base
        stats.update(connected=1, vertices=n, extra=extra, threshold_trials=n.bit_length()+1)


def prices(stats):
    for z, threshold in ((2, 27), (6, 471)):
        a = (1+(z+1)**14)//2
        for t in range(7, 1025):
            assert ((7*t**3+1)*(t-7) >= a+4) == (t >= threshold)
            r = t+1
            n = 32*r**4
            e = n*(7*r**3+1)
            if t >= threshold:
                assert 2*(n+1)+7*e+n*a <= e*r
                stats['paid'] += 1
            stats['thresholds'] += 1
    for r in (*range(8, 1025), *(2**i for i in range(3, 65))):
        s = 8*r**3
        n, R = 4*r*s, r+1
        e = n*(7*r**3+1)+2*(n-1-3*s//2)
        assert e <= 8*n*r**3
        assert R*(e*R+(n+1)*scale(R, 3)) <= 15*n*r**5 < n*(2*r+3)**5
        if r >= 2**33:
            assert 5**14*n*r**5 < n*r**6
            stats['strict'] += 1
        stats['scales'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for test in (certificates, universal, prices):
        counts = Counter()
        test(counts)
        print(test.__name__, dict(counts))
