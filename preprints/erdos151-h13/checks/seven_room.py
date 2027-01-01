"""Seven blanks, eighteen private vertices and 43 marks at 128 edges.

Check the double in the center of the fork, then enumerate contact
counts at the blanks. The latter test allows any degree sequence and
any columns satisfying the local bounds, even without a graph.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from full_side import current as before
from triple_partitions import external_pass


def current(e):
    for row in before(e):
        if e != 128 or row != (7, 18, 43):
            yield row


def deletions():
    # Section 530. Let k be the number of marks and z the spare
    # at a positive vertex with no triple neighbor. Let Z be the
    # spare on its neighbors. Apply the inequality of section 368.
    cuts = set()
    for e in range(127, 130):
        budget = 258-2*e
        for k in (2, 3):
            for d in range(5, 10-k):
                z = 8-d-2*(k == 3)
                for Z in range(128+k-e, budget-z+1):
                    assert z == 3-k and z+Z == budget
                    cuts.add((e, k, 33-d, e-8*d+Z))
        # Section 531. The two endpoint neighborhoods are disjoint.
        # A paying vertex has its label in two distinct triples.
        triples = list(map(set, combinations(range(6), 3)))
        assert max(len(a & b) for a, b in combinations(triples, 2)) == 2
        shares = [(i, j) for i, j in product(range(129-e, budget+1), repeat=2)
                  if i+j <= budget]
        assert shares == [(129-e, 129-e)]
        assert e-8*6+2+shares[0][0] == 83
    assert cuts == {(127, 2, 26, 74), (127, 3, 27, 83)}
    print('missed triples by edges, marks, order and remainder', sorted(cuts))


def fork():
    # Sections 370-372. The two doubles exhaust the spare, so all
    # other nontriples have degree eight. Each blank must see a
    # positive vertex by the deletion floor at order 25.
    assert 43+2*7+18-68 == 7 and 34-7-18-7 == 2
    assert 2*128 == 7*6+2*7+25*8 and 8*8+65 > 128
    marks, center, pair = set(range(6)), {0, 1, 2}, {0, 1}
    ends = [a for a in map(set, combinations(range(6), 3)) if pair <= a and a != center]
    shapes = 0
    for a, b in combinations(ends, 2):
        for q in combinations(marks-pair, 2):
            if not set(q).isdisjoint(a | b):
                continue
            labels = [center, marks-center, marks-center, a, marks-a, b, marks-b,
                      pair, set(q)]
            assert len(labels) == 9 and sum(map(len, labels)) == 43-18
            assert all((0 in z) == (1 in z) for z in labels)
            assert sum(pair <= z for z in labels) == 4
            shapes += 1
    assert shapes == 3
    # Only the two private groups can supply edges in the union.
    # At union size ten the restored graph needs 93 edges at order 28.
    sizes = []
    for i, j in product(range(5), repeat=2):
        union = 4+i+j
        if 38-union > 28 or (union == 10 and 128+43-9*union+i*j < 93):
            continue
        sizes.append((i, j))
    assert sizes == [(3, 4), (4, 3), (4, 4)]
    print('fork shapes', shapes, 'private pairs before contact test', sizes)


def columns(degrees, g, cost):
    # A degree-one blank misses at most two members of any group
    # by the five nonneighbors argument. A two-group costing two
    # misses five blanks of minimum internal degree two. At size
    # three use the missed-blank bound of section 55.
    ranges = []
    for d in degrees:
        low = max(0, g-2 if d == 1 else g-3)
        if (g == 2 and cost == 2 and d == 1) or (g == 3 and cost < 8-d):
            low = max(low, 1)
        ranges.append(range(low, min(g, 4-d)+1))
    for column in product(*ranges):
        if sum(column) == cost and (g != 3 or column.count(0) <= 2):
            yield column


def contacts():
    tested, left = Counter(), set()
    for degrees in combinations_with_replacement(range(1, 4), 7):
        x = sum(degrees)
        if x < 12 or x % 2:
            continue
        room = tuple(7-d for d in degrees)  # reserve one positive per blank
        for groups in combinations_with_replacement(range(5), 6):
            if sum(groups) != 18 or groups[-1] != 4:
                continue
            # Section 320, also charging two for a group of size two.
            base = [max(0, 5*g-10, 4*g-6 if x < 16 else 0, 2*(g == 2))
                    for g in groups]
            extra = sum(room)-sum(base)
            if extra < 0:
                continue
            for costs in product(*(range(c, c+extra+1) for c in base)):
                if sum(costs) > sum(room):
                    continue
                tested[x] += 1
                states = {room}
                for g, c in reversed(list(zip(groups, costs))):
                    options = list(columns(degrees, g, c))
                    states = {rest for state in states for col in options
                              if min(rest := tuple(a-b for a, b in zip(state, col))) >= 0}
                    if not states:
                        break
                if states:
                    assert states == {(0,)*7}
                    left.add((degrees, groups, costs))
    assert tested == {12: 63, 16: 21}
    # Keep even the spurious sequence with three degree-one blanks.
    assert left == {(d, (2, 3, 3, 3, 3, 4), (3, 6, 6, 6, 6, 10))
                    for d in [(1, 1, 2, 2, 2, 2, 2), (1, 1, 1, 2, 2, 2, 3)]}
    print('degree, group and cost lists', dict(sorted(tested.items())), 'remaining', sorted(left))


def last_contact():
    # Only one positive contact at each blank. Where this supplies
    # the pair, the blank must see each of the other four groups.
    # A degree-one blank sees at least two in the full group and
    # at least one in the three-group. Otherwise use only fullness.
    hits = [(d, k) for d in (1, 2, 3) for k in range(4)
            if k >= (d == 1) and d+1+4+max(1, 3-d)+k <= 8]
    assert hits == [(2, 0)]
    # Such blanks all miss the same three-group, hence are pairwise
    # adjacent. The double sees at most one. Zero leaves order 14.
    assert 7+4+3 == 14
    # One leaves order 13 at cap four. Deleting the blank costs
    # four internal incidences and at least one full-group contact.
    available = 12+10+6-2*2-1
    assert available == 23 < 6*4
    print('possible contacts by degree and three-group load', hits,
          'blank degrees available', available, 'required', 6*4)


def sparse():
    source, external, seven = [], [], []
    for e in range(126, 131):
        old, new = set(before(e)), set(current(e))
        assert new <= old and old-new == ({(7, 18, 43)} if e == 128 else set())
        assert all(map(external_pass, old-new))
        source.append(len(new))
        external.append(sum(map(external_pass, new)))
        seven.append(sum(s+2*t+p == 75 for t, p, s in new))
    assert source == [401, 387, 304, 197, 91] and sum(source) == 1380
    assert external == [400, 385, 302, 196, 91] and sum(external) == 1374
    assert seven == [0, 18, 11, 3, 0]
    print('remaining at excess seven', seven, sum(seven))
    print('source', source, sum(source), 'external', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    deletions()
    fork()
    contacts()
    last_contact()
    sparse()
