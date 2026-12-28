"""Five blanks and 23 private vertices at the upper end of the sparse range.

Use the silent triple obstruction of silent_full.py. Enumerate actual
positive labels up to reordering the vertices, keeping the marks named.
The scalar census is independent of the Lean source.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from five129 import current as before
from low127 import gain
from triple_partitions import external_pass


def current(e):
    for t, p, s in before(e):
        if t == 5 and p >= 23:
            continue
        yield t, p, s


def reserve():
    # Mark zero has the sole group of size three. A silent double
    # avoiding zero forces degree four at each blank in a cap-four
    # graph of order thirteen, impossible after reserving row zero.
    assert 5*4 > 40-5-3*6
    # Each positive vertex off that row needs a blank contact. There
    # is at most one such vertex, and the row cannot hold all six.
    assert 40-4-5-5*6 == 1
    assert 8-3 == 5
    # At most three contacts of blanks with positives. Two copies of
    # any triple containing zero need at least three themselves by
    # the cap-four cutoff on their groups and all missed blanks.
    assert 40-4-5*6-3 == 3
    assert 5+3+4+4-13 > 3-1


def rows(s):
    # The high-layer restriction excludes four marks. Put the unique
    # label missing zero first. All remaining triple labels are distinct.
    for outside in (2, 3):
        n = 41-s-(outside == 2)
        if n < 0:
            continue
        for first in combinations(range(1, 6), outside):
            for pairs in combinations(range(1, 6), n):
                for triples in combinations(combinations(range(1, 6), 2), 5-n):
                    labels = [first]+[(0, i) for i in pairs]+[(0, *x) for x in triples]
                    assert len(labels) == 6 and sum(map(len, labels))+23 == s
                    if all(6 <= 4+sum(i in label for label in labels) <= 8 for i in range(1, 6)):
                        yield labels


def check(e, s):
    # Charge two missing degrees per triple. At 41 incidences at least
    # one triple misses every triple, so its neighbors need spare units.
    assert e+s+5 >= 175
    for i in (0, 1):
        for d in range(5, 9):
            assert gain(i, d) >= 3*(8-d)
    deficit = 272-2*e
    spare = deficit-2*(s-35)
    counts = Counter()
    for labels in rows(s):
        head, *others = labels
        disjoint = [t for t in others if set(head).isdisjoint(t)]
        weight = 2*(len(head)-1)*sum(len(t)-1 for t in disjoint)
        counts[len(head), weight] += 1
        if s == 40:
            assert weight <= 12
            continue
        assert len(disjoint) <= 1
        assert len(others)-len(disjoint) >= 4
        if e == 130:
            assert spare < 128+3-e
            continue
        # Two spare units must both be off the triples, so all six
        # triples have degree six. Each outside deficit costs three.
        assert spare == 128+3-e == 2
        g = 6*gain(3, 6)+3*spare
        assert weight < 2*(g+len(head)-1)-24
    if s == 40:
        # Independently minimize the gain over all admissible degrees
        # of the unique double and all possible numbers of fives in T.
        costs = []
        for d in range(5, 8):
            for b in range(6):
                left = spare-(8-d)-b
                if left >= 0:
                    costs.append((5-b)*gain(3, 6)+b*gain(3, 5)+gain(2, d)+3*left)
        assert min(costs) == 8
        assert 12 < 4+2*(min(costs)+1)
    print('edges', e, 'incidences', s, 'profiles', sum(counts.values()),
          'by off-row size and weight bound', dict(sorted(counts.items())))
    return counts


def sparse():
    source, external = [], []
    for e in range(126, 131):
        old, new = set(before(e)), set(current(e))
        removed = {(5, 23, s) for s in (40, 41) if e+s >= 170}
        assert new <= old and old-new == removed
        assert all(map(external_pass, removed))
        assert all(t != 5 or p <= 22 for t, p, s in new)
        source.append(len(new))
        external.append(sum(map(external_pass, new)))
    assert source == [401, 387, 305, 197, 91] and sum(source) == 1381
    assert external == [400, 385, 303, 196, 91] and sum(external) == 1375
    print('source', source, sum(source), 'external', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    reserve()
    for e in (129, 130):
        assert check(e, 41) == {(3, 0): 300, (3, 8): 780}
    assert check(130, 40) == {(2, 4): 120, (2, 8): 420, (2, 12): 150, (3, 0): 210,
                              (3, 4): 600, (3, 8): 870, (3, 12): 740}
    sparse()
