"""Independent restricted-row checks for seven triples at 127 edges."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from missed_pair import current as stage66
from repeat_contacts import current as before
from seven_fork import PAIRS, SIDES, slots
from triple_partitions import external_pass


def fits(pair, side):
    return pair & side in (0, pair)


def payments():
    # Distribute all four units over the missed vertex, its neighbors
    # and the remainder. Use the original deletion floors.
    cases = []
    for marks in (2, 3):
        for degree, floor in ((5, 93), (6, 83), (7, 74), (8, 65)):
            if degree + marks > 9:
                continue
            own = 8-degree-2*(marks == 3)
            for seen in range(5-own):
                if seen >= 8*degree+floor-127:
                    cases.append((marks, degree, own, seen, 4-own-seen))
                    # A neighboring double is disjoint from this open
                    # neighborhood, so only the center can pay it.
                    for n in range(3):
                        if own + 2*n >= 3:
                            assert n >= marks-1
    assert cases == [(2, 7, 1, 3, 0), (3, 6, 0, 4, 0)]
    print('missed (marks, degree, own, neighbors, outside)', cases)


def forks():
    # Fix 012 at the center and order both isolated edges.
    trials = 0
    results = Counter()
    for a, b in product(SIDES, repeat=2):
        if a in (7, 56) or b in (7, 56, a, 63-a):
            continue
        ts = (7, 56, 56, a, 63-a, b, 63-b)
        for n in (2, 3):
            for ds in combinations_with_replacement(PAIRS, n):
                trials += 1
                if not all(fits(d, a) and fits(d, b) for d in ds):
                    continue
                assert all(d == f or not d & f for d, f in combinations(ds, 2))
                # Each leaf needs two units. With three doubles at
                # most one of the four units can come from elsewhere.
                if n == 3 and all(d & 56 for d in ds):
                    continue
                ceiling = sum(slots(ts+ds))
                assert ceiling+2*n <= 26
                results[n, ceiling] += 1
    assert trials == 230400
    assert results == {(2, 20): 288, (2, 21): 360, (2, 22): 216,
                       (3, 19): 72, (3, 20): 144}
    print('fork trials', trials, 'by (doubles, private ceiling)', sorted(results.items()))


def missed_triples():
    # Fix X=012. All pairs are in its complement 345. For two
    # distinct pairs test every possible common partition.
    choices = [d for d in PAIRS if not d & 7]
    for d, f in combinations(choices, 2):
        assert d & f and d | f == 56
        assert {a for a in SIDES if fits(d, a) and fits(f, a)} == {7, 56}
    # In a block of size three without isolates, one side has
    # one copy, the other two. Try both orientations independently.
    caps = Counter()
    for a, b in combinations(SIDES, 2):
        if a in (7, 56) or b in (7, 56, 63-a):
            continue
        ts = (7, a, 63-a, 63-a, b, 63-b, 63-b)
        for n in (2, 3):
            for ds in combinations_with_replacement(choices, n):
                if n == 2 and ds[0] == ds[1]:
                    continue
                if any(all(t & d for t in ts[1:]) for d in ds):
                    continue
                s = 21+2*n+sum(slots(ts+ds))
                assert s <= 47
                caps[n, s] += 1
    assert caps == {(2, 43): 9, (2, 45): 54, (2, 46): 45, (3, 43): 99,
                    (3, 44): 9, (3, 45): 252, (3, 46): 108}
    print('missed triple by (doubles, incidence ceiling)', sorted(caps.items()))


def current(e):
    # Apply the new two-double threshold to the staged inventory,
    # independently of the direct formulas used in repeat_contacts.
    for t, p, s in stage66(e):
        if s+2*t+p == 75:
            if e >= 128 and t+p <= 26 and p > 23:
                continue
            if e == 127 and t+p <= 25 and s > 47:
                continue
        if t == 5 and s == 39 and p > 21:
            continue
        yield t, p, s


def census():
    source, external = [], []
    boundary = []
    for e in range(126, 131):
        old, new = set(before(e)), set(current(e))
        removed = {(2, 23, 48), (3, 21, 48)} if e == 127 else set()
        assert removed <= old and new == old-removed and all(map(external_pass, removed))
        source.append(len(new))
        external.append(sum(map(external_pass, new)))
        if e == 127:
            boundary = sorted((t, p, s) for t, p, s in new
                              if s+2*t+p == 75 and t+p <= 25 and s == 47)
        print(e, 'removed', sorted(removed))
    assert boundary == [(3, 22, 47), (4, 20, 47)]
    assert source == [410, 393, 312, 203, 95] and sum(source) == 1413
    assert external == [408, 391, 310, 202, 95] and sum(external) == 1406
    print('at 47', boundary)
    print('source', source, sum(source), 'external', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    payments()
    forks()
    missed_triples()
    census()
