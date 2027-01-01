"""Five blanks and 23 private vertices at 129 and 130 edges."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from five128_41 import current as before
from five127 import graphs
from low127 import gain
from triple_partitions import external_pass


def current(e):
    for t, p, s in before(e):
        if e <= 129 and t == 5 and s <= 40 and p > 22:
            continue
        yield t, p, s


def contacts():
    # A double either spends one of the three contacts, or the
    # internal blank mass plus the two group costs pays for silence.
    assert 72-3*23-1 == 2
    for pair in (7, 8):
        left = 40-5*(pair-4)-(3*(23-pair)-4*6)
        assert left <= 1
    assert 2*5+23+4*(2+1) > 42+2


def prices():
    for d in range(5, 9):
        for i in range(10-d):
            g = gain(i, d)
            b = 2*(i == 3)+8*(i == 4)
            assert b <= g+2*(d == 5)
            if i <= 2:
                assert b+3*(8-d) <= g+2*(d == 5)+7*(i == 2)
            if i <= 3:
                outside = i <= 1 and d < 8
                assert 2*d+6*(i == 3)+2*(i == 2)+5*outside <= g+16
                f = i == 3 and d == 5
                assert 24 <= g+3*d+4*(i == 3)+5*f+3*(8-d)*(i == 2)
                assert 3*(d < 8) <= g+2*f+(i == 3)+3*(i == 2)
            if i < 2:
                assert g >= 3*(8-d)


def local_graphs(nbr, outside):
    # At most one low vertex lies outside the support in the cases
    # reaching this check. Try every triangle-free extension by it.
    if not outside:
        yield nbr
        return
    assert outside == 1
    for mask in range(64):
        hits = {v for v in range(6) if mask >> v & 1}
        if any(nbr[v] & hits for v in hits):
            continue
        yield [row | ({6} if v in hits else set())
               for v, row in enumerate(nbr)]+[hits]


def impossible(nbr, d):
    # Every distant vertex has degree below eight. Ignoring paths
    # through eights can only overcount the number available.
    low = set(range(len(d)))
    assert max(d) <= 7
    fives = [v for v in low if d[v] == 5]
    if any(nbr[x] & nbr[y] for x, y in combinations(fives, 2)):
        return 'common neighbor'
    for x in low:
        need = 8*d[x]+{5: 93, 6: 83, 7: 74}[d[x]]-129
        if sum(8-d[y] for y in nbr[x]) < need:
            return 'degree deficit'
    for x in fives:
        far = low-{x}-nbr[x]-set().union(*(nbr[y] for y in nbr[x]))
        if len(far) < 3:
            return 'distance'
    raise AssertionError((nbr, d))


def check(q, family):
    r = 5-2*q
    labels = (3,)*r+(2,)*(q+1)+(4,)*q
    triples = set(range(r))
    profiles = [d for d in product(*(range(5, 10-i) for i in labels))
                if d.count(5) <= 2 and sum(8-k for k in d) <= 14]
    counts = Counter()
    maximum = 0
    for edges, nbr in family:
        if any(labels[x]+labels[y] > 6 for x, y in edges):
            continue
        if any(len(nbr[x] & triples) > 1 for x in triples):
            continue
        if q and len(nbr[5]) > 1:
            continue
        counts['graphs'] += 1
        w = sum(2*(labels[x]-1)*(labels[y]-1) for x, y in edges)
        maximum = max(w, maximum)
        assert w <= (32 if q else 28)
        for d in profiles:
            outside = 14-sum(8-k for k in d)
            g = sum(map(gain, labels, d))+3*outside
            if q:
                if sum(8-d[y] for y in nbr[5])+outside < 4:
                    counts['quad neighbors'] += 1
                    continue
                assert g >= 15
            else:
                b = d[:5].count(5)
                assert g+5*b+3*(8-d[5]) >= 22
                assert g+2*b+8 >= 3*6
            if w < 4+2*g:
                counts['gain'] += 1
                continue
            assert not q and b >= 1 and outside <= 1
            counts['needs low graph'] += 1
            for ext in local_graphs(nbr, outside):
                counts[impossible(ext, d+(7,)*outside)] += 1
    print('quads', q, 'profiles', len(profiles), 'maximum', maximum, dict(counts))
    return len(profiles), maximum, counts


def high(family):
    # A quad would require two opposite doubles in at most three slots.
    assert (350-346)//2 > (16+10-23)//2
    count = 0
    centered = 0
    for edges, nbr in family:
        # At 130 edges all twelve missing degrees lie on the six
        # triples. Use the two endpoint sums and the unique center.
        if sum(len(row) >= 2 for row in nbr) > 1:
            continue
        if any(33+4*(len(nbr[x])+len(nbr[y])) > 42+3 for x, y in edges):
            continue
        assert len(edges) <= 3
        # At 129 edges there are two spare units. Even granting
        # every other spare unit to its neighbors, a five needs
        # two triple neighbors for four units of deficit.
        for row in nbr:
            if 2*len(row)+2-1 >= 4:
                assert len(row) == 2
                centered += 1
        if any(2*len(row) < 128+3-130 for row in nbr):
            continue
        assert all(len(row) == 1 for row in nbr)
        count += 1
    assert count == 15 and centered == 240
    print('129 edges, possible centers', centered)
    print('130 edges and 41 incidences, perfect matchings', count)
    # At 130 edges and forty incidences one spare unit is already
    # spent at the double. Check all possible locations of the other.
    labels = (3,)*5+(2,)
    kept = set()
    for d in product(*(range(5, 10-i) for i in labels)):
        outside = 12-sum(8-k for k in d)
        if outside < 0:
            continue
        g = sum(map(gain, labels, d))+3*outside
        if outside:
            assert g >= 13 and 4+2*g > 28
            continue
        kept.add((d[:5].count(5), d[5]))
    assert kept == {(0, 6), (1, 7)}
    print('130 edges and 40 incidences, triple fives and double degree', sorted(kept))


def sparse():
    source, external = [], []
    for e in range(126, 131):
        old, new = set(before(e)), set(current(e))
        assert new <= old and old-new == ({(5, 23, 40)} if e == 129 else set())
        assert all(map(external_pass, old-new))
        assert {s for t, p, s in new if (t, p) == (5, 23)} == (
            set() if e <= 128 else {41} if e == 129 else {40, 41})
        source.append(len(new))
        external.append(sum(map(external_pass, new)))
    assert source == [401, 387, 305, 198, 93] and sum(source) == 1384
    assert external == [400, 385, 303, 197, 93] and sum(external) == 1378
    print('source', source, sum(source), 'external', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    family = list(graphs())
    assert len(family) == 5789
    assert [q for q in range(3) if 2*(5-2*q)+(136-129)*q <= 14] == [0, 1]
    contacts()
    prices()
    assert check(0, family) == (38, 28, {
        'graphs': 542, 'gain': 12006, 'needs low graph': 8590,
        'degree deficit': 43130, 'common neighbor': 14880, 'distance': 3280})
    assert check(1, family) == (20, 30, {
        'graphs': 786, 'quad neighbors': 14148, 'gain': 1572})
    high(family)
    sparse()
