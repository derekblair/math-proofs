"""Check the oriented edge inequality and compare the two four-mark bounds."""
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from mark_sums import charge, margin, triples


def main():
    choices = [sum(1 << i for i in subset) for subset in combinations(range(6), 4)]
    for a in range(64):
        for b in range(64):
            if a & b:
                continue
            i, j = a.bit_count(), b.bit_count()
            count = sum(not (a | b) & ~k for k in choices)
            assert count + charge(i) + charge(j) + (not a)*j <= (
                14 + max(0, i-1)*max(0, j-1) + (not a))
    for e, expected in enumerate((1, 3, 3, 2, 3, 3, 1, 0), 125):
        old = {(t, p, s) for t, p, s in triples(e) if margin(e, t, p, s) >= 0}
        new = set()
        for t, p, s in old:
            slack = 306-2*e-s-t
            r = 7 if s+2*t+p == 68 else 10
            diff = 4*(14*e+22*s+r*slack+t-2589-9*t-3*p) + (s+t-34)**2
            assert diff == margin(e, t, p, s) + 4*t-t*t
            if diff >= 0:
                new.add((t, p, s))
        assert len(old-new) == expected
        if e == 131:
            assert old-new == {(6, 20, 38)} and len(new) == 44
        if e == 132:
            assert len(new) == 7
        print('edges', e, 'old', len(old), 'both', len(new), 'removed', sorted(old-new))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    main()
