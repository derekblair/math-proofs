"""Scalar consequences of the cut searches, pair gains and degree prices.

Run cut65.py and decode65.py separately to replay the graph covers.
"""
from collections import Counter
from itertools import product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut65 import BASES, CORES
from floor127 import departures, current as before, external_pass


def lines():
    inner = departures(19, 39, 5, 4, 62, {12: 11, 13: 15, 14: 20, 15: 25, 16: 32, 17: 38})
    outer = departures(25, 65, 6, 7, 94, {17: 24, 18: 30, 19: 37, 20: 44, 21: 51, 22: 57, 23: 66})
    assert inner == set(BASES) and outer == set(CORES)
    assert 65-39-5 == 21 and 83-39-7 == 37 and 85-39-7 == 39
    print('19/39', sorted(inner))
    print('25/65', sorted(outer))
    for d, c in enumerate((61, 53, 46, 40), 4):
        assert 2*c+2*d*d >= 14*d+80
    assert (27-14)*166 < 27*80
    floors = {5: 93, 6: 84, 7: 75, 8: 66}
    slack = {d: 2*c+2*d*d-12*d-164 for d, c in floors.items()}
    assert slack == {5: 12, 6: 4, 7: 0, 8: 0}
    assert (34-12)*254-34*164 == 12
    assert all(8*d+c-127 == 11-d for d, c in floors.items())
    assert 11-5 > 5
    print('34/127 slack', slack, 'available', 12)


def prices():
    for u, v, n in product(range(7), range(7), range(6)):
        if u+v <= n and 2*v <= n:
            assert comb(u, 2)+v+comb(v, 2) <= comb(n, 2)
    total = 0
    for b in range(4):
        degrees = [6]*b+[7]*(18-2*b)+[8]*(16+b)
        assert len(degrees) == 34 and sum(degrees) == 254
        assert sum(d*(8-d) for d in degrees) == 126-2*b
    for d in range(6, 9):
        for i in range(10-d):
            q = max(i-1, 0)
            gain = (9-i)*comb(6-i, 2)+d*(i*(9-i)//2-7)+14*i-70-9*(i == 0)
            assert 24+5*(i == 3) <= gain+3*(d == 6)+3*q+3*d
            assert 0 <= q <= 8-d
            for a in range(4):
                assert a*(8-d)+3*q+3*d <= a*q+24
            for u in range(11-d, 2*d+1):
                r = int(i == 2 and d == 6)
                assert r <= q and q+r <= 8-d
                for k in range(q, 3):
                    assert ((q-r)*u+48+2*(i == 3)+11*k
                            <= 10*q+6*d+2*gain+2*r+k*(u+d))
                for v in range(u+1):
                    assert (108+4*(d == 7)+13*(i == 3)+2*q*v+q*u
                            <= (8-d)*v+4*u+20*q+4*gain+(d == 6)+12*d)
                    total += 1
    bounds = []
    for n in (3, 4, 5):
        s = 36+n
        bonus = 15-comb(n, 2)
        rhs = 56*s+20*(s-34)+3-2080-192-4*bonus
        assert rhs == 76*n+4*comb(n, 2)-273
        bounds.append(rhs)
    assert bounds == [-33, 55, 147] and 147+2*(54-3*7) == 213
    print('local prices', total, 'bounds at 39, 40, 41', bounds)


def shifted():
    # Use lower bounds for 2G from the degree charges and the
    # shifted inequality, and the restoration upper bound for 2G.
    for t, E, k in [(3, 1, 2), (4, 0, 1)]:
        W = t+6
        admissible = set()
        for b in range(E, 4):
            for D in range(b-E+1):
                for m in range(t*t//2+1):
                    for R in range(3*W+1):
                        cap = 28*40-1040-18*t-18+m-2*R
                        if 2*(54+5*E-3*b-3*W) > W*W//2+cap:
                            continue
                        if 108+2*E+2*k*b <= 10*W+cap+2*D+D*D//2+6*k:
                            admissible.add((b, D, m, R))
        assert admissible == (set() if t == 3 else {(3, 3, 8, 0)})
        for _, D, _, R in admissible:
            assert 12+2*W+2*D > 36+2*R
        print('before the final blank bound', (t, E), sorted(admissible))


def reason(e, t, p, s):
    if e == 127:
        excess = s+2*t+p-68
        if excess > 3:
            return 'excess'
        if s < 40:
            return 'floor'
        if s == 40 and 12*t+13*excess > 55:
            return 'forty'
        if s == 40 and (t > 3 or (t == 3 and excess > 0)):
            return 'shifted'
        if s == 41 and 24*t+13*excess > 213:
            return 'forty-one'
    if s == 39 and t > 3:
        return 'blanks'


def current(e):
    for z in before(e):
        if reason(e, *z) is None:
            yield z


def census():
    source, external = [], []
    for e in range(127, 131):
        old = set(before(e))
        new = {z for z in old if reason(e, *z) is None}
        source.append(len(new))
        external.append(sum(external_pass(z) and z[2] != 39 for z in new))
        print(e, len(old), sorted(Counter(reason(e, *z) for z in old-new).items()),
              'retained', len(new), 'external', external[-1])
        assert {z for z in new if z[2] == 39} == (set() if e == 127 else {(3, 23, 39), (3, 24, 39)})
    assert source == [217, 290, 188, 85] and sum(source) == 780
    assert external == [217, 286, 185, 83] and sum(external) == 771
    print('source', source, sum(source), 'external', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    lines()
    prices()
    shifted()
    census()
