"""Evaluate Pocket115.Restrictions and Pocket115.Support on the §255 joins.

The input graphs have the 22 outsiders in short_pockets order. The four
centers add 28 edges. The last six outsiders are the pair vertices.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys


def rejection(g):
    """Return the first failed condition, or None for an eligible record."""
    assert len(g) == 22 and all(0 <= row < 1 << 22 for row in g)
    mass = 56 + sum(map(int.bit_count, g))
    pairs = sum((row >> 16).bit_count() for row in g[16:])
    assert mass % 2 == pairs % 2 == 0 and mass <= 160
    if mass < 152 + pairs:
        return 'budget'
    degrees = [(row & 65535).bit_count() for row in g[16:]]
    if max(degrees) > 4:
        return 'four'
    labels = [row >> 16 for row in g[:16]]
    blanks = labels.count(0)
    if not pairs:
        contacts = sum(degrees)
        assert contacts == sum(map(int.bit_count, labels))
        if contacts < 18:
            return 'floor'
        total = contacts + 2*blanks
        if total < 20:
            return 'balance'
        if total == 20 and (any(labels.count(1 << i) != 2 for i in range(6)) or
                            any(m.bit_count() > 2 for m in labels)):
            return 'tight'
    if mass == 160 and (pairs or not blanks):
        return 'window'
    return None


def restrictions(g):
    return rejection(g) is None


def first_failure(g, limit=6):
    """Least size of R failing Support, or None through the requested limit."""
    assert len(g) == 22 and 0 <= limit <= 6
    labels = [row >> 16 for row in g[:16]]
    pair_edges = [row >> 16 for row in g[16:]]
    for n in range(limit+1):
        for omitted in combinations(range(6), n):
            mask = sum(1 << i for i in omitted)
            if any(row & ~mask for i, row in enumerate(pair_edges) if not mask >> i & 1):
                continue
            private = [i for i, label in enumerate(labels) if not label & ~mask]
            # A larger violation contains one of size exactly n+2.
            for group in combinations(private, n+2):
                if not any(g[i] >> j & 1 for i, j in combinations(group, 2)):
                    return n
    return None


def support(g, limit=3):
    return first_failure(g, limit) is None


def check(folder):
    for upper in (79, 80):
        totals = Counter()
        raw = Counter()
        retained = Counter()
        with (folder / str(upper)).open() as stream:
            for line in stream:
                g = tuple(map(int, line.split()))
                assert (sum(map(int.bit_count, g)) + 56 == 160) == (upper == 80)
                reason = rejection(g)
                totals[reason or 'retained'] += 1
                n = first_failure(g)
                raw[n] += 1
                if reason is None:
                    retained[n] += 1
        expected = ([6483, 2771, 1017, 1759, 122, 0, 0, 18] if upper == 79 else
                    [33255, 7628, 2446, 3758, 344, 0, 0, 0])
        assert [raw[n] for n in range(7)] + [raw[None]] == expected
        lost = 2 if upper == 79 else 18
        assert totals == Counter(floor=lost, retained=raw.total()-lost)
        assert raw - retained == Counter({0: lost})
        print('limit', upper, 'input', totals.total(), 'first rejection or retained',
              dict(sorted(totals.items())))
        for name, counts in [('raw', raw), ('after restrictions', retained)]:
            failures = [counts[n] for n in range(7)]
            after_three = counts.total() - sum(failures[:4])
            print(name, 'first failed size 0..6', failures, 'pass through 3', after_three,
                  'pass through 6', counts[None])


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit('usage: python3 -IB pocket115.py /path/to/raw/joins')
    check(Path(sys.argv[1]))
