"""Degree deficits at 39 incidences. All counts are necessary conditions."""
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from complementary_triples import CASES
from count_triples import triples
from rounded import after_floor39
from six_floor import direct


def packing():
    # Count matched pairs, then count the three lost degrees at each
    # unmatched center separately from the disjoint open neighborhoods.
    largest = []
    for e in range(126, 131):
        possible = []
        for f in range(35):
            for pairs in range(f//2+1):
                cost = f*(5*8-(e-93))+3*(f-2*pairs)
                if cost <= 34*8-2*e:
                    possible.append(f)
        largest.append(max(possible))
    assert largest == [2, 2, 2, 2, 4]
    floors = [93, 83, 74, 65]
    need = [8*d+floor-128 for d, floor in enumerate(floors, 5)]
    assert need == [5, 3, 2, 1]
    checked = 0
    for d in range(5, 9):
        for i in range(10-d):
            copies = comb(6-i, 2)
            charge = 10-comb(5-i, 2)
            gain = (9-i)*copies+d*(charge-7)+14*i-70-9*(i == 0)
            assert gain == [7*(8-d), 3*(8-d), 0, 2*(d-5), 6][i]
            q = 3*(i == 4)+(i == 3 and d == 6)
            assert gain >= 2*q+3*max(0, 8-d-2*(i >= 2)-(d == 5))
            for n in range(4):
                assert gain-2*q+n*max(i-1, 0) >= n*(d < 8)
                checked += 1
    assert checked == 56
    print('degree-five caps', largest, 'neighbor deficits', need, 'payments', checked)


def surplus():
    # The positive labels have exactly three marks beyond two per vertex.
    # Enumerate sizes and possible degrees of the triples before comparison.
    checked = 0
    for t, p, e in [(4, 24, 127), (5, 22, 127), (5, 22, 128)]:
        u = 34-t-p
        for sizes in combinations_with_replacement(range(2, 5), u):
            if p+sum(sizes) != 39:
                continue
            triples_count = sizes.count(3)
            for degrees in combinations_with_replacement([5, 6], triples_count):
                q = degrees.count(6)+3*sizes.count(4)
                if 4 in sizes:
                    c = (26-p)//2
                    w_max = ((sum(sizes)-u-3)**2+12*c)//2
                else:
                    assert triples_count == 3
                    w_max = 4*(u+q)+2*((u-3)**2//4)
                assert w_max <= 8*t-4+4*q
                gain = 2*q+3*max(0, 272-2*e-2*u-2)
                contacts = max(6*t, p+12 if t == 5 else 0)
                # Minimize over both nonnegative inputs of R + G.
                lower = 10*t-52+contacts+gain+max(t+2*q, gain)
                assert lower > w_max
                checked += 1
    assert checked == 18
    print('surplus profiles', checked)


def blank_graphs():
    # Independently adjoin four private vertices. Their blank neighborhoods
    # are independent. For every independent blank set add all private
    # vertices missed by it, testing the actual one-mark independence cap.
    vertices = range(5)
    pairs = [1 << x | 1 << y for x, y in combinations(vertices, 2)]
    graphs = valid = 0
    by_edges = [0]*7
    for use in product((False, True), repeat=10):
        edges = [p for p, on in zip(pairs, use) if on]
        if len(edges) < 5:
            continue
        if any(sum(p & mask == p for p in edges) == 3
               for mask in range(32) if mask.bit_count() == 3):
            continue
        independent = [mask for mask in range(32) if not any(p & mask == p for p in edges)]
        if max(map(int.bit_count, independent)) > 3:
            continue
        graphs += 1
        by_edges[len(edges)] += 1
        for b in independent:
            if b.bit_count() == 3:
                assert 31 ^ b in independent
        for groups in combinations_with_replacement(independent, 4):
            if all(b.bit_count()+sum(b & g == 0 for g in groups) <= 4 for b in independent):
                assert len(edges) == 5
                valid += 1
    assert by_edges[5:] == [72, 10] and valid == 1920
    print('dense blank graphs', graphs, 'by edge count 5/6', by_edges[5:],
          'valid private extensions', valid)


def ten():
    # Use the original §302 cutoff at each degree. Check the scalar
    # implication for every admissible degree sum and even internal mass.
    cutoff = [1, 3, 6, 9, 14, 18, 24, 30, 37]
    for n in range(8):
        slack = 54+n*n-14*n-cutoff[8-n]
        for d in range(max(n, 5), 8):
            assert 32 <= 4*d+n*(7-d)+3*max(4-n, 0)+n
            assert slack >= 3*max(4-n, 0)
    states = set()
    for e, mass, degree in product(range(126, 129), range(0, 51, 2), range(50, 71)):
        if 6*mass+320 > 290+4*degree:
            continue
        for x in range(0, 11, 2):
            for cost in range(5, (mass+x-38)//2+1):
                for gain in range(max(0, 3*(192-2*e+degree)), cost+1):
                    load = cost-gain
                    states.add((e, mass, degree, x, gain, load))
                    assert 40+load-x <= 32
    assert states == {(128, 38, 65, 10, i, 5-i) for i in range(3, 6)}
    # Each disjoint pair belongs to a unique perfect matching. At most
    # two edges can be present when all three of its labels are selected.
    labels = list(map(frozenset, combinations(range(6), 2)))
    lines = [set(t) for t in combinations(labels, 3) if len(set().union(*t)) == 6]
    assert len(lines) == 15
    caps = [sum(max(0, len(line.intersection(chosen))-1) for line in lines)
            for chosen in combinations(labels, 10)]
    assert len(caps) == 3003 and max(caps) == 17
    survivors = 0
    for groups in combinations_with_replacement(range(5), 6):
        if sum(groups) != 19:
            continue
        for a, b in combinations(range(6), 2):
            g = groups[a]+groups[b]
            rows = [max(5, size+2) for size in groups]
            if sum(rows) > 32 or g-3 > 2:
                continue
            assert g == 5 and sum(rows) == 32 and rows[a] == rows[b] == 5
            # Both touched blanks form an independent pair. At least
            # one of them must see a private vertex on the larger row.
            assert max(groups[a], groups[b])+2 > 4
            survivors += 1
    assert survivors == 3
    print('ten-double states', sorted(states), 'distinct sets', len(caps),
          'edge cap', max(caps), 'tight repeats', survivors)


def census():
    before, after, external = [], [], []
    for e in range(126, 131):
        old = {r for r in triples(e) if direct(e, *r)}
        # Separate staged reconstruction using the earlier filters.
        new = set()
        for t, p, s in after_floor39(e):
            excess = s+2*t+p-68
            if excess == CASES.get(e) or (e == 126 and (excess > 8 or (s == 40 and excess >= 4))):
                continue
            if s == 39:
                if e == 126 or t >= 6:
                    continue
                if e <= 128 and t == 5 and not 20 <= p <= 21:
                    continue
                if e <= 127 and t == 4 and p > 23:
                    continue
            new.add((t, p, s))
        removed = {(5, 19, 39), (5, 22, 39)} if e in (127, 128) else set()
        if e == 127:
            removed.add((4, 24, 39))
        assert removed <= old and new == old-removed
        expected = {(3, 23), (3, 24)} | {(4, p) for p in range(21, 24+(e >= 128))}
        expected |= {(5, p) for p in (range(19, 23) if e >= 129 else (20, 21))}
        assert {(t, p) for t, p, s in new if s == 39} == (expected if e > 126 else set())
        before.append(len(old))
        after.append(len(new))
        external.append(sum(t != 8 or p < 15 or (p == 15 and s >= 42) for t, p, s in new))
    assert before == [449, 427, 323, 207, 96] and sum(before) == 1502
    assert after == [449, 424, 321, 207, 96] and sum(after) == 1497
    assert external == [444, 417, 316, 205, 96] and sum(external) == 1478
    print('source', after, sum(after), 'with external exclusions', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    packing()
    surplus()
    blank_graphs()
    ten()
    census()
