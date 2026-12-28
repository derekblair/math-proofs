"""Seven triples, four units of deficit and six blanks at 127 edges."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from six_places import blank_graphs, profiles


def payments():
    # A matching of size m leaves 7-2m isolated triples. These see all
    # payments. Its edges each split the payments into two groups of two.
    tested = Counter()
    frames = Counter()
    for k in range(2, 5):
        for pay in combinations_with_replacement((1, 2, 3), k):
            if sum(pay) != 4:
                continue
            splits = [s for s in product((0, 1), repeat=k)
                      if sum(a*b for a, b in zip(s, pay)) == 2]
            for m in range(4):
                for bits in product(splits, repeat=m):
                    row = [set(range(2*m, 7)) | {2*j+s[v] for j, s in enumerate(bits)}
                           for v in range(k)]
                    assert all(len(r) >= 4 for r in row)
                    room = [8-d-len(r) for d, r in zip(pay, row)]
                    tested[pay] += 1
                    if k == 4:
                        # Their common isolated triple makes all four
                        # independent. Even allowing overlap with O, too
                        # few edges can reach the complement of S ∪ T ∪ O.
                        for o in (4, 5, 6):
                            assert 34-(k+7+o) >= 14+sum(room)-2*o
                        continue
                    # Each closed blank meets a set of payers of weight
                    # at least two. Ignore possible edges among the blanks.
                    patterns = [s for s in product((0, 1), repeat=k)
                                if sum(a*b for a, b in zip(s, pay)) >= 2]
                    for o in (4, 5, 6):
                        for hits in combinations_with_replacement(patterns, o):
                            degrees = list(map(sum, zip(*hits)))
                            if any(a > b for a, b in zip(degrees, room)):
                                continue
                            if any(len(row[u] & row[v])+sum(s[u]*s[v] for s in hits)
                                   > 6-pay[u]-pay[v] for u, v in combinations(range(k), 2)):
                                continue
                            assert (pay, o, m) == ((2, 2), 4, 3)
                            assert room == degrees == [2, 2] and len(row[0] & row[1]) == 1
                            assert all(sum(s) == 1 for s in hits)
                            frames[pay] += 1
    assert frames == {(2, 2): 8}
    print('payment assignments', sorted(tested.items()), 'survive', sorted(frames.items()))


def blanks():
    # The two free blanks are adjacent. Coverage against each payer
    # requires a common neighbor. If no edge leads into the closed set,
    # choose disjoint triple neighborhoods meeting both payer rows.
    rows = (0b1010101, 0b1101010)
    assert (rows[0] & rows[1]).bit_count() == 1
    choices = [s for s in range(128) if all(s & row for row in rows)]
    contacts = [a.bit_count()+b.bit_count() for a, b in product(choices, repeat=2) if not a & b]
    assert min(contacts) == 3
    tested = Counter()
    for edges, degree, independent, _ in blank_graphs():
        mass = sum(degree)
        if mass > 10:
            assert mass+3*4+2 > 24
            continue
        small = profiles(independent, 3)
        full = profiles(independent, 4)
        if not full or not small:
            continue
        assert min(map(sum, full)) >= 8
        lower = min(map(sum, small))
        for pair in edges:
            closed = set(range(6))-set(pair)
            if any(not any(v in e and closed.issuperset(e) for e in edges) for v in closed):
                continue
            cross = sum(len(closed.intersection(e)) == 1 for e in edges)
            # Only tally the three small groups. The full groups spend
            # at least 24 places and no small group misses a closed blank.
            options = [c for c in small if sum(c)+2*lower+mass+2 <= 24 and all(c[v] for v in closed)]
            for groups in combinations_with_replacement(options, 3):
                cost = mass+sum(map(sum, groups))
                if cost+2 > 24:
                    continue
                tested[mass] += 1
                missed = sum(all(not g[v] for g in groups) for v in pair)
                if cost+2+missed > 24:
                    continue
                assert not cross and cost+min(contacts) > 24
    assert tested and tested[6]
    print('disjoint triple choices', len(contacts), 'minimum contacts', min(contacts))
    print('small-group profiles by blank mass', sorted(tested.items()), 'survive', 0)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    payments()
    blanks()
