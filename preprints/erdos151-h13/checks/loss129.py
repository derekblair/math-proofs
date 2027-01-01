"""Check the 129-edge arithmetic assuming every eight leaves at least 67 edges.

The cut hypothesis requires a separate graph search. This replay concerns
the long layer at forty incidences and its changes to the scalar counts.
"""
from collections import Counter
from itertools import product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from joint_limits import current, external_pass


def local():
    floors = {5: 93, 6: 84, 7: 76, 8: 67}
    demand = {d: 8*d+c-129 for d, c in floors.items()}
    assert demand == {5: 4, 6: 3, 7: 3, 8: 2}
    # A degree profile determines the total neighbor loss in two ways.
    profiles = []
    for a, b in product(range(5), range(8)):
        c = 14-3*a-2*b
        if c < 0:
            continue
        degrees = [5]*a+[6]*b+[7]*c+[8]*(34-a-b-c)
        supply = sum(d*(8-d) for d in degrees)
        assert sum(degrees) == 258
        assert supply+sum(46-d*(8-d)-6*d for d in degrees) == 16
        profiles.append((a, b, c))
    prices = reverse = 0
    for d in range(5, 9):
        for i in range(10-d):
            q = max(0, i-1)
            gain = ((9-i)*comb(6-i, 2)+d*(i*(9-i)//2-7)
                    + 14*i-70-9*(i == 0))
            assert 0 <= q <= 8-d and gain >= 0
            for blanks in range(4):
                assert blanks*((8-d)-q) <= 3*((8-d)-q)
            if i == 3:
                for j in range(7-i):
                    assert max(0, j-1) <= (j >= 2)+(j == 3)
            if i == 4:
                assert d == 5 and all(max(0, j-1) <= 1 for j in range(7-i))
            for u in range(demand[d], 3*d+1):
                r = u+46-d*(8-d)-6*d
                assert r >= 0
                charge = (u*(i >= 2)+(8-d)+2*(i == 3)+14*(i == 4)
                          + 2*(i == 3)*(d-5)+5*(i < 2)*(8-d))
                assert charge <= r+4*(i >= 2)+2*gain
                for z in range(u+1):
                    for k in ([1, 2] if i <= 2 else [2]):
                        assert q*z+6*(i >= 3) <= 3*q+k*r+2*gain
                        prices += 1
                for n in range(d+1):
                    if u <= 3*n:
                        assert n >= 1+(d == 5)
                        assert (n-1)*(8-d-q) >= (i == 3)*(6-d)
                        reverse += 1
    print('degree profiles', len(profiles), 'local prices', prices, 'reverse charges', reverse)


def large_blank_sets():
    assert 15-comb(40-36, 2) == 9
    # Compare the two bounds on ordered weight minus twice the gain.
    for t in (7, 8):
        W = 40+t-34
        upper = 3*W+max(16, 32-6)
        lower = min(1040+18*t+2*(9+R)-28*40-m
                    for R in range(3*W+1) if R+3*(14-W) >= 2*t
                    for m in range(0, 3*t+1, 2))
        assert lower > upper
        print('blanks', t, 'required', lower, 'allowed', upper)


def six_blanks():
    W = 40+6-34
    R = 2*6-3*(14-W)
    assert R == 6
    for p in (19, 20):
        size = 34-6-p
        target = 1040+10*6+2*9+2*p+R-28*40
        assert target == 2*p+4
        counts = Counter()
        for quads in range(3):
            triples = W-size-2*quads
            if triples < 0:
                continue
            for b, outside in product(range(triples+1), range(14-W+1)):
                # Ordered mass on triples and contacts from them to the support.
                for mass in range(0, triples**2//2+1, 2):
                    for links in range(mass, size+(triples-2)*b+1):
                        upper = (16+4*size-14-2*triples-14*quads-2*b-5*outside
                                 + links+mass+10*quads)
                        counts['tested'] += 1
                        if upper >= target:
                            counts['tight'] += 1
                            assert (p, quads, outside) == (19, 0, 0)
                            assert upper-(14-W+triples-b) < target
        assert counts['tested'] and bool(counts['tight']) == (p == 19)
        print('private', p, 'tested', counts['tested'], 'needing reverse charge', counts['tight'])


def census():
    old = {z for z in current(129) if z[2] >= 40}
    dropped = {(t, p, s) for t, p, s in old if s == 40 and (t >= 7 or (t == 6 and p >= 19))}
    assert dropped == ({(6, p, 40) for p in (19, 20)}
                       | {(7, p, 40) for p in range(14, 19)}
                       | {(8, p, 40) for p in range(12, 16)})
    left = old-dropped
    assert (len(old), sum(map(external_pass, old)), len(left), sum(map(external_pass, left))) == (
        186, 185, 175, 175)
    print('129 with the 67-edge cut assumption, removed by blank count',
          sorted(Counter(t for t, _, _ in dropped).items()), 'remaining', len(left))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    local()
    large_blank_sets()
    six_blanks()
    census()
