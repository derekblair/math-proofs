"""Count labelled double graphs by multiplying the disjoint triangle factors.

No orbit reduction or graph backtracking is used. Each state records the edge
count and which marks have been covered by at least one or at least two edges.
"""
from collections import Counter
from itertools import combinations

ALL = 63
MARKS = tuple(1 << i for i in range(6))
PAIRS = tuple(x for x in range(64) if x.bit_count() == 2)


def factors(labels):
    # A triangle must partition all six marks. An eligible edge has
    # just one possible completing label. Thus the factors share no edges.
    for x, y in combinations(labels, 2):
        if x & y:
            continue
        z = ALL ^ x ^ y
        if z not in labels:
            yield [(0, 0, 0), (1, x | y, 0)]
        elif y < z:
            # Empty, one edge, or a two-edge path with a specified center.
            yield ([(0, 0, 0)] + [(1, ALL ^ a, 0) for a in (x, y, z)]
                   + [(2, ALL, a) for a in (x, y, z)])


def count():
    families, before, after = 0, Counter(), Counter()
    for labels in combinations(PAIRS, 8):
        freq = {a: sum(bool(x & a) for x in labels) for a in MARKS}
        if any(n not in (2, 3, 4) for n in freq.values()):
            continue
        families += 1
        good = sum(a for a in MARKS if freq[a] == 2 and
                   all((a | b) in labels for b in MARKS if freq[b] == 4))
        assert good.bit_count() >= 2
        counts = {(0, 0, 0): 1}
        for options in factors(labels):
            new = Counter()
            for (edges, seen, twice), n in counts.items():
                for k, added, both in options:
                    new[edges+k, (seen | added) & good,
                        (twice | both | (seen & added)) & good] += n
            counts = new
        for (edges, _, twice), n in counts.items():
            before[edges] += n
            if twice == good:
                after[edges] += n
    assert families == 2625 and max(before) == 12
    assert [before[i] for i in range(13)] == [
        2625, 34740, 212940, 794400, 1997055, 3541140, 4506570,
        4106340, 2622015, 1120020, 292860, 39060, 1635]
    assert [after[i] for i in range(13)] == [
        0, 0, 10620, 234360, 1232415, 3001500, 4309050,
        4076100, 2622015, 1120020, 292860, 39060, 1635]
    print('families', families, 'before', sum(before.values()), 'after', sum(after.values()))
    print('edges, labelled before, passed, failed')
    for i in range(13):
        print(i, before[i], after[i], before[i]-after[i])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    count()
