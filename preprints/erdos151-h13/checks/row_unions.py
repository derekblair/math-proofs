"""Independent checks on the two row arguments of §§342–349."""
from collections import Counter
from itertools import combinations, product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from blank_partitions import previous
from count_triples import triples
from deficit import graphs
from rounded import after_floor39
from triple_partitions import external_pass


def orientations():
    marks = set(range(6))
    cuts = [(s, marks-s) for s in map(set, combinations(marks, 3)) if 0 in s]
    visits = 0
    for first, second in combinations(cuts, 2):
        for copies in product(range(7), repeat=4):
            if sum(copies) != 7 or sum(copies[:2]) in (0, 7):
                continue
            visits += 1
            assert any(len(first[i] & second[j]) == 2 and copies[i]+copies[2+j] >= 4
                       for i, j in product(range(2), repeat=2))
    assert visits == comb(10, 2)*(comb(10, 3)-2*8)

    # Number the copies consecutively. Allow any edges between
    # complementary sides, even if they leave a block disconnected.
    tested = 0
    failures = Counter()
    for a, b, c, d in product(range(8), repeat=4):
        if a+b+c+d != 7 or a+c < 4:
            continue
        sides = [0]*a + [1]*b + [2]*c + [3]*d
        pairs = [(i, j) for i, j in combinations(range(7), 2) if sides[i] ^ sides[j] == 1]
        for code in range(1 << len(pairs)):
            adj = [0]*7
            for k, (i, j) in enumerate(pairs):
                if code >> k & 1:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
            if any((x & y).bit_count() > 2 for x, y in combinations(adj, 2)):
                continue
            light = any(n.bit_count() < 2 for n, side in zip(adj, sides) if side in (0, 2))
            if a+b and c+d:
                assert light
                tested += 1
            elif not light:
                failures[a, b, c, d] += 1
    # Dropping the second block really does break the conclusion.
    assert tested == 3040 and failures == {(4, 3, 0, 0): 78, (0, 0, 4, 3): 78}
    print('oriented allocations', visits, 'two-block graphs', tested,
          'one-block exceptions', sum(failures.values()))


def restoration():
    feasible = [(i, j, common) for i, j in product(range(8), repeat=2)
                for common in range(4, min(i, j)+1) if 38-i-j+common <= 28]
    assert feasible == [(7, 7, 4)]
    # Count possible edges between the two exclusive parts directly.
    cross = [(i, j) for i in range(3) for j in range(3, 6)]
    cuts = 0
    for code in range(1 << len(cross)):
        for slack in range(7):
            if 126+44-(9*10-slack)+code.bit_count() < 93:
                continue
            cuts += 1
            assert slack >= 4
            # Try every distribution of the remaining deficit on
            # the six neighbors with at most one triple among them.
            for r in (0, 1):
                for paid in product(range(7-slack), repeat=6):
                    if sum(paid)+slack <= 6:
                        assert 8*6-2*r-sum(paid) > 126-83
    assert cuts == 57
    print('row lengths and intersection', feasible, 'cuts with sufficient restored edges', cuts)


def positive_graphs():
    counts = Counter()
    limits = Counter()
    total = 0
    for adj in graphs(6):
        total += 1
        high = [i for i, n in enumerate(adj) if n.bit_count() >= 4]
        assert len(high) <= 2 and all(not (adj[i] >> j & 1) for i, j in combinations(high, 2))
        # The first three vertices carry triples. Count actual products
        # and impose the common-neighbor test on each pair of triples.
        if any(3*(n & 7).bit_count()+2*(n >> 3).bit_count() > 6 for n in adj[:3]):
            continue
        w = sum(2*(1+(i < 3))*(1+(j < 3)) for i, j in combinations(range(6), 2)
                if adj[i] >> j & 1)
        for q in product((0, 1), repeat=3):
            if not sum(q) or any((adj[i] & adj[j]).bit_count() > q[i]+q[j]
                                 for i, j in combinations(range(3), 2)):
                continue
            assert w <= 24+4*sum(q)
            counts[sum(q)] += 1
            limits[sum(q)] = max(limits[sum(q)], w)
    assert total == 5789 and sum(counts.values()) == 19867 and limits == {1: 28, 2: 28, 3: 28}
    # A quad leaves total weight six and has at most one positive neighbor.
    assert (9-3)**2+12*((16+10-24)//2) == 2*24
    print('triangle-free graphs', total, 'charged graphs', sorted(counts.items()),
          'maximum weights', sorted(limits.items()))


def payments():
    cases = 0
    for d in range(5, 9):
        for i in range(10-d):
            q = 3*(i == 4)+(i == 3 and d == 6)
            gain = (9-i)*comb(6-i, 2)+d*i*(9-i)//2+14*i-70-9*(i == 0)-7*d
            for n in (range(2) if i == 1 else range(4)):
                assert 2*n*(d < 8)+2*q <= 2*n*max(0, i-1)+gain
                cases += 1
    assert cases == 48
    # With one contact from each blank to each full group,
    # two blanks choosing the same member would be independent.
    valid = 0
    for hits in product(range(4), repeat=4):
        if any(hits.count(i)+3 > 4 for i in range(4)):
            continue
        valid += 1
        assert len(set(hits)) == 4
    assert valid == 24
    for e, q in product(range(126, 129), range(5)):
        low = 2*q + 3*max(272-2*e-2*6-2, 0)
        room = 52+24+4*q-40-2*low
        assert room <= 24
        if room == 24:
            assert e == 128 and low < 2*4+2*q
    print('vertex payments', cases, 'full group assignments', valid)


def census():
    before, after, combined = [], [], []
    for e in range(126, 131):
        old = {(t, p, s) for t, p, s in triples(e) if previous(e, t, p, s)
               and (t != 8 or p <= 15)
               and (e != 126 or s+2*t+p != 75 or (s == 44 and t >= 5))}
        new = set()
        for t, p, s in after_floor39(e):
            excess = s+2*t+p-68
            if e <= 128 and excess > (6 if e == 126 else 7):
                continue
            if e == 126 and (s < 40 or (s == 40 and excess > 3)):
                continue
            if s == 39 and (t >= 6 or (e <= 128 and
                    ((t == 4 and p > 23) or (t == 5 and p not in (20, 21))))):
                continue
            if t != 8 or p <= 15:
                new.add((t, p, s))
        removed = set()
        if e == 126:
            removed = {(t, 31-2*t, 44) for t in range(5, 9)}
        if e == 128:
            removed = {(4, 24, 39)}
        assert removed <= old and new == old-removed and all(map(external_pass, removed))
        assert {r for r in new if not external_pass(r)} == new & {(8, 15, 40), (8, 15, 41)}
        before.append(len(old))
        after.append(len(new))
        combined.append(sum(map(external_pass, new)))
        print(e, 'removed', sorted(removed))
    assert before == [417, 404, 318, 206, 96] and sum(before) == 1441
    assert after == [413, 404, 317, 206, 96] and sum(after) == 1436
    assert combined == [411, 402, 315, 205, 96] and sum(combined) == 1429
    print('source', after, sum(after), 'with external exclusions', combined, sum(combined))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    orientations()
    restoration()
    positive_graphs()
    payments()
    census()
