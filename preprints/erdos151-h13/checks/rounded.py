"""Replay the rounded neighbor deficits at 126 edges and the long-row census."""
from itertools import combinations_with_replacement
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from deficit import previous


def rounded(d):
    return (9-d)//2


def local():
    floors = {25: 65, 26: 74, 27: 83, 28: 93}
    profiles = cases = 0
    for d in range(5, 9):
        ceiling = 126-floors[33-d]
        limit = (8*d-ceiling+1)//2
        assert limit == (4, 3, 2, 2)[d-5]
        # The closed deletion removes precisely the sum of neighbor degrees.
        sums = [sum(map(rounded, row))
                for row in combinations_with_replacement(range(5, 9), d)
                if sum(row) <= ceiling]
        assert min(sums) == limit
        profiles += len(sums)
        cost = floors[33-d]+d*d-6*d-81
        for i in range(10-d):
            marks = i+2*(i == 0)+(i == 1)
            assert marks == 2+max(0, i-2)
            assert 13*marks+d*rounded(d)+7*d <= limit+2*cost+80
            cases += 1
    # On summing, the neighbor weights count each rounded(d) exactly d times.
    budget = 22*126-2754
    bound = (80*34+2*budget-7*252)//13-2*34
    assert cases == 14 and budget == 18 and bound == 8
    print('neighbor degree profiles', profiles, 'vertex cases', cases, 'excess bound', bound)
    return bound


def after_floor39(e):
    """Apply the preceding tests in their degree-sum form."""
    m = 2*e
    for t, p, s in previous(e):
        q = max(0, s+3*t+2*p-102)
        if q*(264-m)+2*m+4*s+8*t+4*p > 816:
            continue
        if 5236+4*s+8*t+4*p+q*(6+2*max(0, 256-m)) > 22*m:
            continue
        if t == 5 and p > 23:
            continue
        if s == 39 and ((t == 5 and p > 22) or (t == 6 and p > 19)):
            continue
        if m == 252 and s == 39 and 2*t+p != 29:
            continue
        yield t, p, s


def census(bound):
    before, after = [], []
    for e in range(126, 131):
        rows = set(after_floor39(e))
        removed = {(t, p, s) for t, p, s in rows if e == 126 and s+2*t+p-68 > bound}
        if e == 126:
            assert len(removed) == 11 and all(s+2*t+p == 77 for t, p, s in removed)
            print('126 edges, excluded triples', sorted(removed))
        before.append(len(rows))
        after.append(len(rows-removed))
    assert before == [495, 434, 332, 210, 99] and sum(before) == 1570
    assert after == [484, 434, 332, 210, 99] and sum(after) == 1559
    print('remaining by edge count', after, 'total', sum(after))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    census(local())
