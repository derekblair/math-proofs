"""Scalar counts after the order-33 and excess-six bounds."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from joint_limits import current, external_pass


def census():
    for d, c in enumerate((93, 84, 76, 67, 56), 4):
        assert 2*c+2*d*d >= 8*d+176
    assert (33-8)*232 < 33*176 and 116-7-66 == 43
    assert 28*9-117 == 135
    for e in (129, 130):
        old = {(t, p, s) for t, p, s in current(e) if s >= 40 and
               (e > 129 or s > 40 or t < 6 or (t == 6 and p <= 18))}
        assert all(map(external_pass, old))
        blank = {z for z in old if z[2] <= 41 and e+z[0] > 135}
        excess = {(t, p, s) for t, p, s in old if e == 129 and s+2*t+p == 74 and s > 44}
        assert blank == {129: {(7, p, 41) for p in range(13, 19)},
                         130: {(6, p, 40) for p in range(16, 21)}}[e]
        assert excess == {129: {(2, 24, 46), (3, 23, 45)}, 130: set()}[e]
        kept = old - blank - excess
        assert len(kept) == {129: 167, 130: 78}[e]
        print(e, 'from', len(old), 'blanks', len(blank), 'excess', len(excess),
              'retained', len(kept))
    print('sparse', 167+78)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    census()
