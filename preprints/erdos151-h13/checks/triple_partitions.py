"""Arithmetic checks for the two next excess levels. No residual graph search."""
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from complementary_triples import CASES
from count_triples import triples
from rounded import after_floor39
from six_floor import direct


def degrees():
    floors = {5: 93, 6: 83, 7: 74, 8: 65}
    for d, floor in floors.items():
        cost = floor+d*d-6*d-81
        for i in range(10-d):
            charge = 2*max(0, i-2)+5*(d == 5)+(i <= 2)*max(0, 7-d)
            assert charge <= cost+2*(i == 4)
        for e in (126, 127):
            assert 8*d-e+floor >= 137-e-d
    assert 2*7+5 > 22*126-2754 and 93+5*7-126 == 2
    assert 2*8+(132-127) > 272-2*127
    # At 127 edges, allow both spare units anywhere in one neighborhood,
    # then distribute them across the disjoint neighborhoods of an edge.
    assert 272-2*127-2*8 == 2
    for a, b in product(range(3), repeat=2):
        if a+b <= 2:
            assert (3-a+1)//2 >= 1 and (4-a+1)//2+(4-b+1)//2 >= 3

    # At 126 edges count all possible ordered masses m,n and crossing k.
    # Sum both the raw and the rounded inequalities on each degree class.
    for b, z in [(7, 6), (8, 4)]:
        possible = []
        for m, k, n in product(range(0, 6*b+1, 2), range(7*z+1), range(0, 7*z+1, 2)):
            to_six, to_seven = 6*b-m-k, 7*z-k-n
            if min(to_six, to_seven) < 0:
                continue
            counts = [(b, m, k), (z, k, n), (34-b-z, to_six, to_seven)]
            if all(2*u+v >= count*need and u+v >= count*((need+1)//2)
                   for (count, u, v), need in zip(counts, (5, 4, 3))):
                possible.append((m, k, n))
        if b == 8:
            assert possible == [(16, 8, 0)]
        else:
            assert len(possible) == 20 and min(m for m, k, n in possible) == 12
            assert min(m for m, k, n in possible if n >= 8) == 14
    # The missed double itself cannot belong to either neighborhood.
    for a, b in product(range(32), repeat=2):
        if a.bit_count() >= 4 and b.bit_count() >= 5:
            assert (a & b).bit_count() > 6+7-10
    print('degree counts at 126 edges', (7, 6), (8, 4), 'spare at 127 edges', 2)


def blocks():
    # Enumerate all labelled graphs up to order five, not just bipartite ones.
    visited, totals, maxima = 0, [], [0]
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        masses = []
        for mask in range(1 << len(pairs)):
            visited += 1
            adj = [0]*n
            for i, (a, b) in enumerate(pairs):
                if mask >> i & 1:
                    adj[a] |= 1 << b
                    adj[b] |= 1 << a
            if all((adj[a] & adj[b]).bit_count() <= (0 if adj[a] >> b & 1 else 2)
                   for a, b in pairs):
                masses.append(2*mask.bit_count())
        totals.append(len(masses))
        maxima.append(max(masses))
        assert 3*max(masses)+8 <= 8*n
    assert visited == 1099
    assert totals == [1, 2, 7, 41, 378] and maxima[1:] == [0, 2, 4, 8, 10]
    for a, b, c in product(range(1, 6), repeat=3):
        if a+b+c == 7:
            assert maxima[a]+maxima[b]+maxima[c] < 12
        if a+b == 7:
            assert maxima[a]+maxima[b] < 14

    marks = frozenset(range(6))
    parts = [(side, marks-side) for side in map(frozenset, combinations(marks, 3)) if 0 in side]
    assert len(parts) == 10
    pairs = list(combinations(parts, 2))
    assert len(pairs) == 45
    for left, right in pairs:
        # Compute the row support directly from every allowed label.
        labels = {s for side in left+right for r in range(1, 4) for s in combinations(side, r)}
        supports = [set().union(*(s for s in labels if i in s)) for i in marks]
        assert sum(3+len(u) for u in supports) == 44
    cutoff = [1, 3, 6, 9, 14, 18]
    for r in (7, 8):
        sizes = (v for v in product(range(1, 5), repeat=4) if sum(v) == r)
        assert max(sum(cutoff[6-k]-1 for k in v) for v in sizes) == 84-4*r
    print('small graphs', totals, 'ordered maxima', maxima[1:], 'partition pairs', len(pairs))


def blank_budget():
    counts, peaks, tight = [], [], set()
    for t, floor in [(5, 4), (6, 6), (7, 12), (8, 20)]:
        bounds = []
        for groups in combinations_with_replacement(range(5), 6):
            if 2*t+sum(groups) < 32:
                continue
            for x in range(floor, 3*t+1, 2):
                a, b = {5: (3, 6), 6: (3, 4) if x == 6 else (4, 8),
                        7: (4, 6) if x < 16 else (5, 10), 8: (4, 5)}[t]
                left = 8*t-x-sum(max(0, a*g-b) for g in groups)
                bounds.append(left)
                if left >= t+3:
                    tight.add((t, sum(groups), x))
        counts.append(len(bounds))
        peaks.append(max(bounds))
    assert counts == [24, 84, 135, 150] and peaks == [6, 8, 10, 10]
    assert tight == {(7, 18, 16)}
    print('private group and blank mass cases', counts, 'max contacts', peaks)


def external_pass(row):
    t, p, s = row
    return t != 8 or p < 15 or (p == 15 and s >= 42)


def census():
    before, after, external = [], [], []
    for e in range(126, 131):
        old = {(t, p, s) for t, p, s in triples(e) if direct(e, t, p, s)
               and (s != 39 or ((e >= 129 or t != 5 or p in (20, 21))
                                and (e >= 128 or t != 4 or p <= 23)))}
        # Reconstruct the new census independently with the staged filters.
        new = set()
        for t, p, s in after_floor39(e):
            excess = s+2*t+p-68
            if excess == CASES.get(e) or (e == 126 and (excess > 8 or (s == 40 and excess >= 4))):
                continue
            if s == 39:
                if e == 126 or t >= 6 or (e <= 128 and t == 5 and not 20 <= p <= 21):
                    continue
                if e <= 127 and t == 4 and p > 23:
                    continue
            if e == 126 and excess == 7 and s != 44 and (t, p, s) != (7, 18, 43):
                continue
            if e == 127 and excess == 8:
                continue
            new.add((t, p, s))

        target = {(t, p, s) for t, p, s in old if s+2*t+p == e-51 and e <= 127}
        high = {r for r in target if r[2] > 44}
        if e == 126:
            assert len(target) == 34 and len(high) == 23
            assert new & target == {(4, 23, 44), (5, 21, 44), (6, 19, 44),
                                    (7, 17, 44), (7, 18, 43), (8, 15, 44)}
            removed = high | {(5, 22, 43), (6, 20, 43), (6, 21, 42), (7, 19, 42), (8, 16, 43)}
        elif e == 127:
            assert len(target) == 16 and len(high) == 12
            assert sorted(3*t+p+24-50 for t, p, s in target-high) == [12, 13, 14, 14]
            removed = target
        else:
            removed = set()
        assert removed <= old and new == old-removed
        before.append(len(old))
        after.append(len(new))
        assert sum(not external_pass(r) for r in removed) == int(e <= 127)
        external.append(sum(map(external_pass, new)))
    assert before == [449, 424, 321, 207, 96] and sum(before) == 1497
    assert after == [421, 408, 321, 207, 96] and sum(after) == 1453
    assert external == [417, 402, 316, 205, 96] and sum(external) == 1436
    print('source', after, sum(after), 'with external exclusions', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    degrees()
    blocks()
    blank_budget()
    census()
