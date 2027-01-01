"""Check four extra units of weight at 126 edges and forty incidences."""
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from complementary_triples import CASES
from forty_cost import cost, gain
from rounded import after_floor39


def local():
    kinds = 0
    for d in range(5, 9):
        for i in range(10-d):
            kinds += 1
            v, f, z = i >= 2, d == 5, i == 4
            q, b = v*(d-5), (i == 3)*(d-5)
            # A quad requires two missing units below seven
            # among its neighbors with at most two marks.
            missing = (i <= 2)*max(0, 7-d)
            assert 2*missing+2*max(0, i-2)+3*z <= cost(d)
            assert v <= q+f and 4*v+3*f <= cost(d)+2*q
            assert 24+3*q+2*max(i-1, 0)+4*z <= gain(i, d)+3*d+11*v+2*f
            assert 24+3*q+2*b <= gain(i, d)+3*d+9*v
    # In the triple walk n counts neighbors among four triples.
    # Each endpoint on the triples contributes q = degree minus five.
    for n, (inside, q) in product(range(5), [(0, 0), (1, 0), (1, 1)]):
        assert n*n+2*n*q >= 5*n-6+4*q
        assert n*n+2*n*q >= 3*n-2+inside*(2*n-4)+4*q
    for q in range(3):
        for n in range(6+q):
            assert n*n+2*n*q >= 9*n+7*q-20
    assert kinds == 14
    print('vertex cases', kinds, 'triple walk cases', 15)


def profiles(t, z):
    """Ambient degree multisets by label size, retaining the quad charge."""
    sizes = t, 32-2*t, t-2+z, 4-2*z, z
    assert sum(sizes) == 34 and sum(i*n for i, n in enumerate(sizes)) == 40
    choices = []
    for i, n in enumerate(sizes):
        options = []
        for ds in combinations_with_replacement(range(5, min(8, 9-i)+1), n):
            c = sum(map(cost, ds))
            if c <= 18 and 8*n-sum(ds) <= 20:
                missing = sum(max(0, 7-d) for d in ds) if i <= 2 else 0
                options.append((sum(ds), c, sum(gain(i, d) for d in ds), missing, ds.count(5)))
        choices.append(options)
    by_sum = {}
    for option in choices[1]:
        by_sum.setdefault(option[0], []).append(option)
    for a, c, d, e in product(choices[0], *choices[2:]):
        support = c[0]+d[0]+e[0]
        for b in by_sum.get(252-support-a[0], ()):
            _, charge, payment, missing, fives = map(sum, zip(a, b, c, d, e))
            if charge <= 18 and missing >= 2*z:
                yield support-5*(t+2), fives, payment


def slots(t):
    """Enumerate triple graphs and numbers of incident doubles per triple."""
    p, doubles = 32-2*t, t-2
    pairs = list(combinations(range(4), 2))
    totals = set()
    checked = 0
    for mask in range(1 << len(pairs)):
        edges = [(a, b) for j, (a, b) in enumerate(pairs) if mask >> j & 1]
        adj = [set() for _ in range(4)]
        for a, b in edges:
            adj[a].add(b)
            adj[b].add(a)
        if any(adj[a] & adj[b] for a, b in edges):
            continue
        for ds in product(range(doubles+1), repeat=4):
            # Neighbors use only the three opposite marks. Each mark
            # allows six occurrences including all its private vertices.
            # Adjacent triples partition the marks into opposite sets.
            used = [2*d+3*len(row) for d, row in zip(ds, adj)]
            if max(used)+p-12 > 18 or any(used[a]+used[b]+p > 36 for a, b in edges):
                continue
            checked += 1
            counts = [d+len(row) for d, row in zip(ds, adj)]
            ell, k = sum(counts), 2*len(edges)
            assert max(counts) <= doubles
            if t == 5 and ell == 12:
                assert max(map(len, adj)) <= 1 and k <= 4
            totals.add((ell, k))
    assert checked == (540, 2260, 6256)[t-4]
    assert len(totals) == (25, 41, 54)[t-4]
    print('blanks', t, 'slot profiles', checked, 'distinct (links, triple mass)', len(totals))


def bounds(t):
    p, u, W = 32-2*t, t+2, t+6
    contacts = min(sum(2*t-4 if j == 4 else t for j in groups)
                   for groups in combinations_with_replacement(range(5), 6) if sum(groups) == p)
    offset = 10*t+contacts-82
    assert offset == (-18, 2, 18)[t-4]
    # The deletion budget is 18. Four extra units cost eight before
    # charging each quad three directly and four at its neighbors:
    # deleting it leaves at least 93 edges, hence neighbor degree
    # sum at most 126-93 = 33, two short of 5*7.
    assert 5*7-(126-93) == 2 and 8+7*2 > 18
    assert not list(profiles(t, 2))
    quads = list(profiles(t, 1))
    assert len(quads) == (80, 95, 93)[t-4]
    actual = list(profiles(t, 0))
    assert len(actual) == (245, 291, 274)[t-4]
    slots(t)
    # Also test the relaxed scalar hypotheses without requiring any
    # degree profile. M is the internal degree sum of the support.
    lower, cap = (36, 50, 58)[t-4], W*W//2
    assert min(offset+2*g for q, f, g in actual) == lower
    # Each group has at least p-20 private vertices, or p-18 at
    # six blanks by the reserve bound. On either opposite mark the
    # private vertices and the neighboring doubles have cap five.
    assert p-(18 if t == 6 else 20) >= 2
    assert min(offset+2*g for q, f, g in quads) >= lower+8
    assert lower+8 > 2*3*3+(W-3)**2//2
    through, tested = 0, 0
    for q, f in product(range(2*u+1), range(35)):
        if u > q+f or 4*u+3*f > 18+2*q:
            continue
        payment = max(0, 68+3*q-9*u-2*f)
        need = offset+2*payment
        assert need >= lower
        if need > cap:
            continue
        through += 1
        M = (20*u+(2*u-9)*q)//8
        if t <= 5:
            # w = 4*ell + mass on the doubles = M + 2*ell + k.
            for ell in range(4*(u-4)+1):
                k = 4 if ell == 12 else 8
                assert need > min(4*ell+(u-4)**2//2, M+2*ell+k)
                tested += 1
            continue
        # For six blanks use only the two moments on the triples and
        # the exterior degree bound. Allow all even k through eight.
        if q+8 <= 2*u:
            M = min(M, (18+8*(5*u+q)-45*u)//2)
        for b, k in product(range(5), range(0, 9, 2)):
            ell = min((3*u+b)//2, u+8+b-k)
            high = M+2*ell+k
            assert offset+2*max(payment, 60+3*q+2*b-9*u) > high
            tested += 1
    assert through == (9, 7, 10)[t-4] and tested == (81, 91, 250)[t-4]
    print('no quad', len(actual), 'one quad', len(quads), 'weight floor', lower, 'through cap', through,
          'scalar comparisons', tested)


def census():
    before, after, external = [], [], []
    for e in range(126, 131):
        rows = {(t, p, s) for t, p, s in after_floor39(e)
                if (e != 126 or (s >= 40 and s+2*t+p <= 76 and (s != 40 or 2*t+p <= 32)))
                and s+2*t+p-68 != CASES.get(e)}
        before.append(len(rows))
        if e == 126:
            boundary = {(t, p, s) for t, p, s in rows if s == 40 and 2*t+p == 32}
            assert boundary == {(t, 32-2*t, 40) for t in range(4, 9)}
            rows -= {(t, 32-2*t, 40) for t in range(4, 7)}
        after.append(len(rows))
        external.append(sum(t != 8 or p < 15 or (p == 15 and s >= 42) for t, p, s in rows))
    assert before == [454, 430, 326, 210, 99] and sum(before) == 1519
    assert after == [451, 430, 326, 210, 99] and sum(after) == 1516
    assert external == [445, 423, 321, 208, 99] and sum(external) == 1496
    print('source', after, sum(after), 'with eight-blank exclusions', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    local()
    for t in range(4, 7):
        bounds(t)
    census()
