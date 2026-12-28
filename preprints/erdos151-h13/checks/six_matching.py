"""Check the six-blank exclusion at 21 private vertices and 40 incidences."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from repeat_contacts import current as stage67
from spare_rows import current as before
from triple_partitions import external_pass


# Every group has size three or four, with total 21.
GROUPS = (3, 3, 3, 4, 4, 4)


def contacts():
    room, silent, repeat = [], [], []
    for x in range(6, 19, 2):
        cost = [3*g-4 if x == 6 else 4*g-8 for g in GROUPS]
        left = 48-x-sum(cost)
        room.append(left)
        for i, j in combinations(range(6), 2):
            size = 6+GROUPS[i]+GROUPS[j]
            # A silent double gives cap four on these groups and all
            # blanks. Two copies leave cap three after removing hits.
            if size <= 13:
                silent.append(left-max(0, 6*(size-9)-x-cost[i]-cost[j]))
            repeat.append(size-8)
    cap, quiet, copies = max(room), max(silent), min(repeat)
    assert (cap, quiet, copies) == (4, 2, 4)
    # A third double is silent or costs one more contact. Two doubles
    # leave too little for three triples in a block with both sides used.
    assert copies > quiet and copies+1 > cap
    assert max(quiet, cap-2) < 2*6+21+4*3-42
    print('positive contacts, silent ceiling, repeat cost', cap, quiet, copies)


def degrees():
    minima = {}
    for q, t, d in product(range(8), repeat=3):
        if q+t+d != 7 or 4*q+3*t+2*d != 40-21:
            continue
        # Up to 128 edges every blank needs a deficient neighbor.
        # At least one lies outside the positive support, costing three.
        costs = []
        for fives in range(t+1):
            if q+fives > 2:
                continue
            charge = 3*q+t-fives
            for load in range(3*4+1):
                gain = 2*charge+max(3, 6-load)
                costs.append(20+load+2*gain)
        minima[q, t, d] = min(costs)
        assert min(costs) >= 41+8*q
        if q:
            # All positive neighbors of a quad use the same pair.
            assert d >= 3 and (12-3)**2+12 < 2*min(costs)
            for e in (129, 130):
                slack = 306-2*e-40-6
                assert 8*5+93-e > slack+1
    assert minima == {(0, 5, 2): 41, (1, 3, 3): 49, (2, 1, 4): 57}
    print('sparse minima by quads, triples, doubles', sorted(minima.items()))


def shared_limit():
    marks = set(range(6))
    sides = list(map(set, combinations(marks, 3)))
    counts = Counter()
    for a, b in combinations(map(set, combinations(marks, 2)), 2):
        common = [s for s in sides if not (a | b) & s]
        opposite = [s for s in sides if not a & s and b <= s]
        counts[len(common), len(opposite)] += 1
        if common:
            # Three identical triples leave cap three on their private
            # groups, which together have more than eight members.
            side, = common
            assert not opposite and sum(GROUPS[i] for i in side) > 8
    assert counts == {(1, 0): 60, (0, 2): 45}
    print('pair choices by common triples and opposite orientations', sorted(counts.items()))
    return 2


def supports():
    # Label the triples 0..4. Enumerate all matchings and both double
    # neighborhoods on them, then try the optional edge on the doubles.
    triples = range(5)
    pairs = list(combinations(triples, 2))
    limit = shared_limit()
    totals = Counter()
    maximum = 0
    for m in range(3):
        for edges in combinations(pairs, m):
            ends = {x for e in edges for x in e}
            if len(ends) != 2*m:
                continue
            nbr = [set() for _ in triples]
            for i, j in edges:
                nbr[i].add(j)
                nbr[j].add(i)
            free = [set(s) for k in range(6) for s in combinations(triples, k)
                    if all(i not in s or j not in s for i, j in edges)]
            for left, right in product(free, repeat=2):
                shared = left & right
                touched = left | right
                opposite = sum(i in touched and j in touched for i, j in edges)
                # Sharing a triple puts the pairs inside one three-set.
                # Meeting opposite ends of an edge makes them disjoint.
                if shared and opposite:
                    continue
                hits = [int(i in left)+int(i in right) for i in triples]
                # Two degree fives use the whole slack at 129 edges.
                # The other triples have degree six and doubles seven.
                for i, j in pairs:
                    if {i, j} <= left or {i, j} <= right:
                        continue  # degree fives cannot share a neighbor
                    deficit = [2+int(k in (i, j)) for k in triples]
                    assert any(sum(deficit[u] for u in nbr[k])+hits[k]
                               < 8*(8-deficit[k])+(93 if k in (i, j) else 83)-129
                               for k in triples)
                for joined in (0, 1):
                    if joined and shared:
                        continue
                    w = 4*(2*m+sum(hits))+2*joined
                    maximum = max(maximum, w)
                    totals[m] += 1
                    # At least four degree sixes give gain at least eight.
                    # Repeats require four contacts on top of the private
                    # cost of 36, hence P >= 44 and R >= 4.
                    assert w < 44+4+2*8-22
                    if w < 36:
                        continue
                    if shared:
                        # Two common triples on a block with an edge
                        # require at least three blank hits.
                        if len(shared) > limit:
                            continue
                        assert len(shared) == 2 and shared & ends
                        charge = 33+4*3-42
                    else:
                        # Each edge uses both doubles on opposite sides.
                        # Count both blocks, or a single larger one.
                        assert m == opposite == 2
                        charge = min(2*(33+4*2+2-42), 33+4*4+2-42)
                    assert w < 36+2*charge
    assert totals == {0: 1267, 1: 6910, 2: 6225} and maximum == 40
    print('supports by matching size', sorted(totals.items()), 'maximum weight', maximum)


def current(e):
    for t, p, s in stage67(e):
        if e == 127 and s+2*t+p == 75 and t+p <= 25 and s > 47:
            continue
        if t == 6 and p == 21 and s == 40:
            continue
        yield t, p, s


def census():
    source, external = [], []
    for e in range(126, 131):
        old, new = set(before(e)), set(current(e))
        removed = {(6, 21, 40)} if e >= 128 else set()
        assert removed <= old and new == old-removed and all(map(external_pass, removed))
        source.append(len(new))
        external.append(sum(map(external_pass, new)))
        print(e, 'removed', sorted(removed))
    assert source == [410, 393, 311, 202, 94] and sum(source) == 1410
    assert external == [408, 391, 309, 201, 94] and sum(external) == 1403
    print('source', source, sum(source), 'external', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    contacts()
    degrees()
    supports()
    census()
