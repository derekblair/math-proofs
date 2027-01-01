"""Seven triples at 127 edges. Check the missed center and fork arguments."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from low_limits import current
from seven_fork import MARKS, PAIRS, SIDES, slots


def missed():
    # Fix X=012. The two centers specify the two other paths.
    pairs = [d for d in PAIRS if not d & 7]
    totals = Counter()
    for a, b in combinations(SIDES, 2):
        if a in (7, 56) or b in (7, 56, 63-a):
            continue
        ts = (7, a, 63-a, 63-a, b, 63-b, 63-b)
        for ds in combinations_with_replacement(pairs, 3):
            # Each double meets another triple and each path has a
            # double at a leaf. We relax all other adjacency tests.
            if any(all(t & d for t in ts[1:]) for d in ds):
                continue
            if any(all(d & k != d for d in ds) for k in (a, b)):
                continue
            rows = {i: cap+sum(bool(t & i) for t in ts+ds)
                    for i, cap in zip(MARKS, slots(ts+ds))}
            if (a & b).bit_count() >= 2:
                short = a & b
            else:
                short = (a ^ b) & 56
                assert short & a and short & b
            assert short.bit_count() >= 2
            assert all(n <= (7 if i & short else 8) for i, n in rows.items())
            assert sum(rows.values()) <= 46
            totals[(a & b).bit_count(), sum(rows.values())] += 1
    print('missed by (common marks, incidence ceiling)', sorted(totals.items()))
    return totals


def forks():
    # Fix the center at 012. Keep both orders and orientations of
    # the isolated edges. Each end needs a double on the other side.
    trials = 0
    totals = Counter()
    for a, b in product(SIDES, repeat=2):
        if a in (7, 56) or b in (7, 56, a, 63-a):
            continue
        ends = (a, 63-a, b, 63-b)
        ts = (7, 56, 56)+ends
        for ds in combinations_with_replacement(PAIRS, 3):
            trials += 1
            if any(d & t not in (0, d) for d in ds for t in (a, b)):
                continue
            if any(all(d & t for d in ds) for t in (56,)+ends):
                continue
            inside = {d for d in ds if not d & 56}
            assert len(inside) == 1 and len(set(ds)) == 2
            d, = inside
            e, = set(ds)-inside
            assert not d & e and e & 7 and e & 56
            assert sum(slots(ts+ds)) == 20
            totals[ds.count(d), ds.count(e)] += 1
    print('fork trials', trials, 'by (inside, crossing)', sorted(totals.items()))
    return trials, totals


def boundary():
    cases = {(t, p, s, 27-t-p) for t, p, s in current(127)
             if s+2*t+p == 75 and t+p <= 25 and s >= 47}
    assert cases == {(3, 22, 47, 2), (4, 20, 47, 3)}
    print('at 47 (blanks, private, incidences, doubles)', sorted(cases))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    assert missed() == {(1, 46): 36, (2, 44): 9, (2, 46): 18}
    assert forks() == (195840, {(1, 2): 72, (2, 1): 72})
    boundary()
