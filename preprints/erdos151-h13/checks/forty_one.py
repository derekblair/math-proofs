"""Replay the four long-row exclusions at 40 and 41 incidences."""
from collections import Counter
from itertools import combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from blank_partitions import previous
from count_triples import triples
from deficit import graphs
from rounded import after_floor39
from triple_partitions import external_pass


def degrees(e, t):
    """Enumerate degree multisets in each label class, retaining full deficits."""
    p, s = 33-2*t, 167-e
    u, excess = 34-t-p, s+2*t+p-68
    best, cases = {}, Counter()
    for q in range(excess//2+1):
        r = excess-2*q
        z = u-q-r
        assert 4*q+3*r+2*z+p == s
        for tri in combinations_with_replacement((5, 6), r):
            for dbl in combinations_with_replacement((5, 6, 7), z):
                support = (5,)*q+tri+dbl
                deficit = 272-2*e-sum(8-d for d in support)
                if deficit < 0:
                    continue
                # Count vertices of degree five, six and seven off the
                # positive support. Pay only the private rate of three.
                for a in range(deficit//3+1):
                    for b in range((deficit-3*a)//2+1):
                        c = deficit-3*a-2*b
                        if a+b+c > t+p:
                            continue
                        f = a+support.count(5)
                        six = b+support.count(6)
                        cost = 7*f+2*six
                        if cost > 22*e-2754 or f > 2:
                            continue
                        # At a quad the five neighbors have at most two
                        # marks. No two quads share a neighbor.
                        if 2*a+b+sum(7-d for d in dbl) < (128-e)*q:
                            continue
                        if (deficit+sum(8-d for d in dbl)) < (133-e)*q:
                            continue
                        assert 2*excess+(3+2*(128-e))*q <= cost
                        gain = 3*deficit+6*q+2*tri.count(6)
                        Q = sum(d-5 for d in support)
                        if e == 126:
                            assert u <= Q+f and 4*u+3*f <= 18+2*Q
                            assert 60+3*Q+2*(s+t-34)+4*q <= gain+11*u+2*f
                            assert q == 0 and gain >= (31 if t == 5 else 28)
                        else:
                            assert gain+6*t >= 48+4*q
                        best[q] = min(gain, best.get(q, gain))
                        cases[q] += 1
    expected = {
        (126, 5): ({0: 5}, {0: 31}),
        (126, 6): ({0: 8}, {0: 28}),
        (127, 5): ({0: 40, 1: 32}, {0: 18, 1: 22}),
        (127, 6): ({0: 48, 1: 33}, {0: 12, 1: 16}),
    }
    assert (cases, best) == expected[e, t]
    print(e, 'blanks', t, 'profiles by quads', sorted(cases.items()), 'minimum gain', best)
    return best


def weights(r, z):
    """Try all triangle-free graphs on r triples and z doubles.
    Split off the doubles and generate their independent neighborhoods.
    """
    totals, maxima = Counter(), Counter()
    for graph in graphs(r):
        n = [row.bit_count() for row in graph]
        bound = max((n[i]+n[j] for i in range(r) for j in range(i)
                     if graph[i] >> j & 1), default=0)
        if bound > 3:
            continue
        free = [m for m in range(1 << r)
                if all(not (m >> i & 1 and m & row) for i, row in enumerate(graph))]
        for hits in product(free, repeat=z):
            links = sum(m.bit_count() for m in hits)
            for edge in range(1+int(z == 2 and not hits[0] & hits[1])):
                d = [n[i]+sum(m >> i & 1 for m in hits) for i in range(r)]
                w = 4*sum(n)+4*links+2*edge
                assert w == 4*sum(d)+2*edge
                if z <= 1:
                    for k in (2, 3, 4):
                        if any(d[i]+d[j] > k for i in range(r) for j in range(i)
                               if graph[i] >> j & 1):
                            continue
                        assert 2*sum(d) <= r*k
                if r == 5:
                    assert sum(n) <= 6
                    for m in hits:
                        assert sum(n) <= 2*max(n)*(5-m.bit_count())
                    assert not edge or links <= 5
                # Any edge with endpoint sum three needs at least
                # three blank contacts by the two-side bound.
                key = 'three' if bound == 3 else 'lower'
                totals[key] += 1
                maxima[key] = max(maxima[key], w)
    expected = {
        (6, 0): (76, 330, 24, 32),
        (6, 1): (2809, 10050, 36, 48),
        (5, 1): (542, 1050, 28, 36),
        (5, 2): (15982, 26910, 40, 48),
    }
    assert (totals['lower'], totals['three'], maxima['lower'], maxima['three']) == expected[r, z]
    print('triples', r, 'doubles', z, 'graphs', sorted(totals.items()),
          'maximum weight', sorted(maxima.items()))
    return maxima


def local_checks():
    for i, d in product(range(5), range(5, 9)):
        if d+i > 9:
            continue
        surcharge = 3*(i == 4)+(i == 3 and d == 6)
        assert max(i-2, 0)+2*(i == 4) <= surcharge+(d == 5)
    for k, n, extra in product(range(2, 5), range(6), range(2)):
        d = n+extra
        assert 2*d+k*n <= 2*n*d+k
    for left, right, contacts in product(range(1, 5), range(1, 5), range(7)):
        if 33+4*(left+right) <= 42+contacts:
            assert left+right <= 3 and (contacts >= 3 or left+right == 2)
    # With two copies of a double, their blank neighborhoods
    # together must leave at most eight vertices on the two marks.
    for a, b in product(range(3, 5), repeat=2):
        assert 42+6+a+b-8 >= 46


def payments():
    for e, t in product((126, 127), (5, 6)):
        p, s = 33-2*t, 167-e
        best = degrees(e, t)
        # Independently minimize over partitions of p and internal
        # blank edge counts. Allow the weaker private cost at six.
        row_floor, contact_cap = 100, 0
        for groups in combinations_with_replacement(range(5), 6):
            if sum(groups) != p:
                continue
            private = sum(max(0, 3*g-6 if t == 5 else 4*g-8) for g in groups)
            contact_cap = max(contact_cap, 8*t-(4 if t == 5 else 6)-private)
            row_floor = min(row_floor, sum(2*t-4 if g == 4 else t for g in groups))
        assert (row_floor, contact_cap) == ((35, 3) if t == 5 else (42, 6))
        r = s+2*t+p-68
        maxima = weights(r, 34-p-t-r)
        base = 2*(34*70-15*(160-4*9)-1-14*s)+10*t
        minimum = base+row_floor+2*best[0]
        print('required before load', minimum)
        assert maxima['lower'] < minimum and maxima['three'] < minimum+6
        for q, gain in best.items():
            if not q:
                continue
            # Reserve four contacts above 42 when two neighbors
            # of the quad carry the same pair at six blanks.
            for h in range(6):
                if p+2*h > 16+10:
                    continue
                paid = max(row_floor, p+22+(p-18)) if h >= 2 else row_floor
                need = base+paid+2*gain
                assert 2*need > (s+t-34-3)**2+12*h
    print('all four relaxed weight tests fail')


def census():
    before, after, external = [], [], []
    for e in range(126, 131):
        old = {(t, p, s) for t, p, s in triples(e) if previous(e, t, p, s)
               and (t != 8 or p <= 15) and (t != 7 or p <= 18)
               and (e != 126 or s+2*t+p <= 74)
               and not (e <= 128 and (t, p, s) == (4, 24, 39))}
        new = set()
        for t, p, s in after_floor39(e):
            total = s+2*t+p
            if e <= 128 and total > (74 if e == 126 else 75):
                continue
            if e == 126 and (s < 40 or (s == 40 and total > 71)):
                continue
            if s == 39 and (t >= 6 or (e <= 128 and
                    ((t == 4 and p > 23) or (t == 5 and p not in (20, 21))))):
                continue
            if (t == 8 and p > 15) or (t == 7 and p > 18):
                continue
            if (e, s) in ((126, 41), (127, 40)) and 2*t+p > 32:
                continue
            new.add((t, p, s))
        removed = {126: {(5, 23, 41), (6, 21, 41)},
                   127: {(5, 23, 40), (6, 21, 40)}}.get(e, set())
        assert removed <= old and new == old-removed and all(map(external_pass, removed))
        if removed:
            assert max(2*t+p for t, p, s in new if s == 167-e) == 32
        assert {r for r in new if not external_pass(r)} == new & {(8, 15, 40), (8, 15, 41)}
        before.append(len(old))
        after.append(len(new))
        external.append(sum(map(external_pass, new)))
        print(e, 'removed', sorted(removed))
    assert before == [412, 401, 314, 204, 96] and sum(before) == 1427
    assert after == [410, 399, 314, 204, 96] and sum(after) == 1423
    assert external == [408, 397, 312, 203, 96] and sum(external) == 1416
    print('source', after, sum(after), 'with external exclusions', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    local_checks()
    payments()
    census()
