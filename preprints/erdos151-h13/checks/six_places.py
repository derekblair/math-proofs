"""Local finite checks for six blanks and 21 private vertices, §§412–419."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from six_matching import current as before
from triple_partitions import external_pass


BLANKS = range(6)
PAIRS = list(combinations(BLANKS, 2))


def blank_graphs():
    # Keep one labeling per orbit, checking triangle freedom and cap three.
    seen = set()
    for bits in range(1 << len(PAIRS)):
        if bits in seen:
            continue
        edges = [e for k, e in enumerate(PAIRS) if bits >> k & 1]
        masks = [0]*6
        for x, y in edges:
            masks[x] |= 1 << y
            masks[y] |= 1 << x
        if any(masks[x] & masks[y] for x, y in edges):
            continue
        independent = [s for s in range(64)
                       if all(not (s >> x & 1 and s >> y & 1) for x, y in edges)]
        if any(s.bit_count() >= 4 for s in independent):
            continue
        orbit = {sum(1 << PAIRS.index(tuple(sorted((p[x], p[y])))) for x, y in edges)
                 for p in permutations(BLANKS)}
        seen.update(orbit)
        yield edges, tuple(m.bit_count() for m in masks), independent, len(orbit)


def profiles(independent, n):
    # Private vertices are independent. Their blank neighborhoods must
    # be independent too. Test every independent subset of the blanks
    # together with all group members it misses, then forget identities.
    result = set()
    for group in combinations_with_replacement(independent, n):
        if all(s.bit_count()+sum(not s & g for g in group) <= 4 for s in independent):
            result.add(tuple(sum(g >> x & 1 for g in group) for x in BLANKS))
    return result


def places():
    graphs, retained = Counter(), Counter()
    reps = 0
    for edges, degree, independent, multiplicity in blank_graphs():
        reps += 1
        graphs[len(edges)] += multiplicity
        small, full = (profiles(independent, n) for n in (3, 4))
        if not small or not full:
            continue
        costs = [min(map(sum, block)) for block in (small, full)]
        assert costs[0] >= (5 if len(edges) == 3 else 4) and costs[1] >= 8
        # A state records the used degree and number of missed groups
        # at each blank. Complete the six groups in order of increasing size.
        states = {(degree, (0,)*6)}
        for k, block in enumerate([small]*3+[full]*3):
            remaining = max(2-k, 0)*costs[0]+min(5-k, 3)*costs[1]
            next_states = set()
            available = {}
            for used, missed in states:
                room = 48-sum(used)-remaining
                if room not in available:
                    available[room] = [c for c in block if sum(c) <= room]
                for contacts in available[room]:
                    new = tuple(a+b for a, b in zip(used, contacts))
                    if max(new) > 8:
                        continue
                    missing = tuple(a+(b == 0) for a, b in zip(missed, contacts))
                    # Coverage needs room for a positive neighbor at a
                    # miss. The independent neighborhood uses 6-m marks.
                    if all(u+(m > 0) <= 8 and u+m <= 9 for u, m in zip(new, missing)):
                        next_states.add((new, missing))
            states = next_states
        for used, _ in states:
            free = tuple(i for i in BLANKS if used[i] < 8)
            assert len(free) <= 2 and (len(free) < 2 or free in edges)
            assert any(used[i] == used[j] == 8 for i, j in edges)
            retained[len(edges), len(free)] += 1
    print('blank graphs', sorted(graphs.items()), 'orbits', reps)
    print('states by edges and free blanks', sorted(retained.items()))
    assert reps == 15 and sum(graphs.values()) == 2812
    assert retained == {(3, 0): 1, (3, 2): 3, (4, 2): 4}


def gain(i, d):
    copies = comb(6-i, 2)
    return max(0, 9*copies+d*(i*(9-i)//2)+14*i-70-9*(i == 0)-copies*i-7*d)


def weights():
    # One side of a fork has two copies, hence keeps at most 13.
    # If both do, even the four untouched blanks count twice.
    assert 21+2*4 > 13+13 and 21+6+4 > 17+13
    assert 6+3+3 > 8+1+1  # two copies of a double
    assert 256+2*41+2*6 > 346+2  # quad shortfall
    for d in range(5, 9):
        assert (274-254)//2-d >= 2
        for i in range(10-d):
            r = (8-d) if i <= 1 else 0
            assert 4*i+6*(i == 0)+2*(i == 1)+2*(i == 4)+5*r+2*d <= gain(i, d)+22
    for q in range(4):
        t, d = 6-2*q, 1+q
        assert t+d+q == 7 and 3*t+2*d+4*q == 20
        if q >= 2:
            assert q*(264-254)+2*254+4*41+8*6+4*21 > 816
            continue
        lower = 4*41+6*6+2*21+2*q+5*4+2*254-22*34
        need = 2*21+2*lower-38-2*6
        assert (lower, need) == (22+2*q, 36+4*q)
        # All matchings of a fixed size are isomorphic. Enumerate the
        # double neighborhoods, a possible double edge, and the quad hit.
        counts = Counter()
        for m in range(t//2+1):
            masks = [u for u in range(1 << t)
                     if all((u >> (2*k)) & 3 != 3 for k in range(m))]
            for nbr in product(masks, repeat=d):
                for edge, hit in product(range(d), range(q+1)):
                    if edge and nbr[0] & nbr[1]:
                        continue
                    h = sum(u.bit_count() for u in nbr)
                    w = 4*(2*m+h)+2*edge+6*hit
                    counts[w] += 1
                    assert w <= need
                    if w == need:
                        # Zero blank load forces every double onto the
                        # three small marks. Then two doubles cannot meet.
                        if edge:
                            assert 2+2 > 3
                            continue
                        assert (q, m, h) == (0, 3, 3)
                        assert max(3+1+m, 4+m) == 7
                        assert 2*21+2*lower-36-2*6 > w
        assert max(counts) == need
        assert (sum(counts.values()), counts[need]) == [(175, 8), (1348, 4)][q]
        print('quads', q, 'supports', sum(counts.values()), 'maximum', max(counts),
              'at maximum', counts[need])


def current(e):
    for t, p, s in before(e):
        if (t, p) == (6, 21) and ((e == 127 and s == 41) or (e >= 128 and s == 42)):
            continue
        yield t, p, s


def census():
    source, external = [], []
    removed = {127: (6, 21, 41), 128: (6, 21, 42), 129: (6, 21, 42)}
    for e in range(126, 131):
        old, new = set(before(e)), set(current(e))
        cut = {removed[e]} if e in removed else set()
        assert old-new == cut and new <= old and all(map(external_pass, cut))
        source.append(len(new))
        external.append(sum(map(external_pass, new)))
        print(e, 'removed', sorted(cut))
    assert source == [410, 392, 310, 201, 94] and sum(source) == 1407
    assert external == [408, 390, 308, 200, 94] and sum(external) == 1400
    print('source', source, sum(source), 'external', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    places()
    weights()
    census()
