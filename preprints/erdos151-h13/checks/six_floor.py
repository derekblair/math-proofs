"""Six blanks force forty incidences. Independent arithmetic and label replay."""
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from complementary_triples import CASES
from count_triples import triples
from rounded import after_floor39


def contacts():
    # Each full group costs eight. Every row costs at least six.
    for p in (17, 18):
        costs = []
        for g in combinations_with_replacement(range(5), 6):
            if sum(g) != p:
                continue
            paid = sum(max(6, 2*n) for n in g)
            for a, b in combinations(g, 2):
                # Two copies leave at most eight vertices at cap three.
                load = max(0, 6+a+b-8)
                assert paid >= max(36, 12+2*(p-a-b))
                costs.append(paid+load)
        assert len(costs) == (150 if p == 17 else 135)
        assert min(costs) == 22+p
        base = 2*(520+9*6-14*39)-8*6
        assert base == 8
        print('private', p, 'group pairs', len(costs), 'repeat floor', base+min(costs))


def repeated():
    # Recompute the slack of the outside-incidence line at each internal
    # degree, including the actual ambient degree at the end of a walk.
    cutoff = [1, 3, 6, 9, 14, 18, 24, 30, 37]
    slack = [54+n*n-14*n-cutoff[8-n] for n in range(8)]
    assert slack == [17, 11, 6, 3, 0, 0, 0, 2]
    assert all(c >= 3*max(0, 4-n) for n, c in enumerate(slack))
    assert 7*47 <= 11*(11+19) < 7*48  # the internal degree sum is even
    for i in (0, 1):
        gaps = []
        for a in range(6+i):
            # a double neighbors of the triple, each with one contact
            # to it. The other 9-a doubles have at most 2+i to that side.
            side = a + (9-a)*(2+i)
            reserve = a*(2-i) + 3*max(0, 4*a-side)
            required = 48+4*i-2*a
            gaps.append(7*required+reserve-10*(10+19))
        assert gaps == ([46, 34, 22, 10, 4, 7] if i == 0 else [74, 61, 48, 35, 22, 18, 23])
        print('triple degree', 5+i, 'gaps', gaps)


def distinct():
    # Independently maximize edges by splitting all possible disjoint
    # pairs into the fifteen perfect matchings. An allowed edge belongs
    # to just one such triangle. Further triangles can only lower the cap.
    marks = set(range(6))
    pairs = list(map(frozenset, combinations(marks, 2)))
    lines = [set(t) for t in combinations(pairs, 3) if set().union(*t) == marks]
    assert len(lines) == 15
    for x, y in combinations(pairs, 2):
        assert sum({x, y} <= line for line in lines) == x.isdisjoint(y)
    # Check the walk bound for all 64 neighborhoods at each center.
    for x in pairs:
        pool = [y for y in pairs if y.isdisjoint(x)]
        assert len(pool) == 6
        for mask in product((0, 1), repeat=6):
            near = [y for y, used in zip(pool, mask) if used]
            walks = sum(y.isdisjoint(z) for y in near for z in near)
            assert walks >= 2*len(near)-6
    triple = {0, 1, 2}  # all choices equivalent by permutation
    for d in (11, 9):
        checked = max_edges = max_weight = 0
        for labels in combinations(pairs, d):
            checked += 1
            # The analytic proof uses degrees of marks and counts ordered
            # walks whose endpoints have disjoint labels.
            f = [sum(a in x for x in labels) for a in marks]
            allowed = sum(x.isdisjoint(y) for x in labels for y in labels)
            assert sum(f) == 2*d and allowed+sum(n*n for n in f) == d*d+d
            assert allowed <= d*d-13*d+72
            cap = sum(max(0, len(line.intersection(labels))-1) for line in lines)
            assert 6*cap <= 6*d+allowed
            a = sum(x.isdisjoint(triple) for x in labels) if d == 9 else 0
            assert a <= 3
            max_edges = max(max_edges, cap)
            max_weight = max(max_weight, 2*cap+4*a)
        print('doubles', d, 'label sets', checked, 'edge cap', max_edges,
              'ordered weight cap', max_weight)
        assert (checked, max_edges, max_weight) == ((1365, 19, 38) if d == 11 else (5005, 14, 40))


def direct(e, t, p, s):
    """Apply the scalar formulas directly to the original inventory."""
    m = 2*e
    if s < 39 or (t >= 6 and s < 40):
        return False
    if (t == 5 and p > 23-(s == 39)) or (t == 7 and p > 19) or (t == 8 and p > 16):
        return False
    total = s+2*t+p
    slack = 306-m-s-t
    room = min(t*t, 4*t)+(s+t-34)**2
    rate = 7 if total == 68 else 10
    if 4*(2589+9*t+3*p) > 28*m+88*s+4*rate*slack+room:
        return False
    if s == 39 and 4*(2526+6*t+2*p) > 28*m+76*s+4*(9 if total == 69 else rate)*slack+room:
        return False
    quads = max(0, s+3*t+2*p-102)
    if quads*(264-m)+2*m+4*total > 816:
        return False
    if 5236+4*total+quads*(6+2*max(0, 256-m)) > 22*m:
        return False
    if m == 252 and (s < 40 or total >= 76 or (s == 40 and 2*t+p > 31)):
        return False
    return m not in (254, 256) or m+2*total != 408


def census():
    before, after, external = [], [], []
    left39 = {(t, p) for t, lo, hi in [(3, 23, 24), (4, 21, 24), (5, 19, 22)]
              for p in range(lo, hi+1)}
    for e in range(126, 131):
        old = set()
        for t, p, s in after_floor39(e):
            excess = s+2*t+p-68
            if excess == CASES.get(e):
                continue
            if e == 126 and (s < 40 or excess > 8 or (s == 40 and excess >= 4)):
                continue
            if t == 6 and s == 39 and p > 18:
                continue
            old.add((t, p, s))
        new = {r for r in old if r[0] < 6 or r[2] >= 40}
        assert old-new == ({(6, 17, 39), (6, 18, 39)} if e > 126 else set())
        assert new == {r for r in triples(e) if direct(e, *r)}
        assert {(t, p) for t, p, s in new if s == 39} == (left39 if e > 126 else set())
        before.append(len(old))
        after.append(len(new))
        external.append(sum(t != 8 or p < 15 or (p == 15 and s >= 42) for t, p, s in new))
    assert before == [449, 429, 325, 209, 98] and sum(before) == 1510
    assert after == [449, 427, 323, 207, 96] and sum(after) == 1502
    assert external == [444, 420, 318, 205, 96] and sum(external) == 1483
    print('source', after, sum(after), 'with external exclusions', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    contacts()
    repeated()
    distinct()
    census()
