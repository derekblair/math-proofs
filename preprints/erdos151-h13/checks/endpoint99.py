"""Check the degree arithmetic of the 131-edge test and all paired additions.

The floor at 69 for an eight assumes the 67- and 68-edge copy tests
and absence of a copy. These checks do not certify those hypotheses.
"""
from ast import literal_eval
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cover94 import BASE
from floor_extensions import canonical_order, valid, vertices
from tight_chain import FAMILY


def arithmetic():
    # Check the local cut and capped-loss implications on degree multisets.
    trials = 0
    for d, floor in zip(range(5, 9), (93, 84, 76, 69), strict=True):
        for ns in combinations_with_replacement(range(5, 9), d):
            cut = 131-sum(ns)
            if cut < floor:
                continue
            trials += 1
            assert min(ns) < 8
            weights = [min(2, 8-k) for k in ns]
            assert sum(weights) >= 1+(d == 8)
            if d == 8 and min(ns) >= 6:
                assert sum(weights) == cut-67
    print('admissible neighbor degree multisets', trials)
    cases = {}
    # a,b,c count fives, sixes, sevens. Sum over the low vertices
    # first, counting each edge there twice and each six at least once more.
    for a in range(4):
        for b in range(6):
            c = 10-3*a-2*b
            if c < 0:
                continue
            low = a+b+c
            high = 34-low
            assert 5*a+6*b+7*c+8*high == 262
            total = 10*a+12*b+7*c
            assert total == 70-11*a-2*b
            feasible = []
            for twice in range(low, low*(low-1)+1):
                if twice % 2 or twice+b+2*high > total:
                    continue
                assert a == 0 and b <= 2
                needed = 3*high+twice+b-total
                assert needed >= 12+5*b
                feasible.append(needed)
            if feasible:
                cases[a, b, c] = min(feasible)
    assert cases == {(0, 0, 10): 12, (0, 1, 8): 18, (0, 2, 6): 22}
    print('fives, sixes, sevens and minimum number of cuts at 69', cases)
    for d in range(6, 9):
        for i in range(10-d):
            assert i+2*(i == 0)+(i == 1) <= 2+(d == 6)
    source = (FAMILY/'RamseyEndpointLists.lean').read_text()
    rows = literal_eval(source.split('def at131 : List Counts :=')[1].split('def at132')[0].strip())
    before = {(t, p, s) for t, p, s in rows if t < 6 and s >= 40}
    after = {(t, p, s) for t, p, s in before if s+2*t+p <= 70}
    old = {(4, p, 40) for p in range(20, 25)}
    assert len(before) == 22 and old <= before
    assert before-after == {(3, 24, 41), (4, 23, 40), (4, 24, 40)}
    print('source', len(before), 'filtered', len(after), 'removed', sorted(before-after))
    assert len(after-old) == 16
    print('after previous external checks', len(after-old), sorted(after-old))


def controls():
    # Positive controls do not assume that an arbitrary graph contains BASE.
    pairs = [(i, j) for i, j in combinations(range(34), 2)
             if BASE[i].bit_count() == BASE[j].bit_count() == 7
             and not BASE[i] >> j & 1 and not BASE[i] & BASE[j]]
    assert len(pairs) == 13
    classes = set()
    hist = Counter()
    for a, b in combinations(pairs, 2):
        if set(a) & set(b):
            continue
        g = list(BASE)
        for x, y in (a, b):
            g[x] |= 1 << y
            g[y] |= 1 << x
        assert valid(g, 8, 131)
        cuts = [131-sum(g[y].bit_count() for y in vertices(row))
                for row in g if row.bit_count() == 8]
        assert len(cuts) == 24
        key, _ = canonical_order(g)
        classes.add(key)
        hist[cuts.count(68)] += 1
    assert hist == {4: 12, 6: 24, 7: 12, 8: 18} and len(classes) == 15
    print('paired controls at 131, numbered forms', len(classes), 'cuts at 68', sorted(hist.items()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    arithmetic()
    controls()
