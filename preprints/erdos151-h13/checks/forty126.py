"""Independent arithmetic for the 126-edge long layer at 39 incidences."""
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from complementary_triples import CASES, FLOORS
from rounded import after_floor39


def local():
    checked = 0
    for d in range(5, 9):
        cost = FLOORS[33-d] + d*d - 6*d - 81
        assert cost >= 2*max(0, 7-d) + 3*(d == 5)
        for i in range(3):
            if d+i > 9:
                continue
            gain = (9-i)*comb(6-i, 2) + d*(i*(9-i)//2-7)-70-9*(i == 0)+14*i
            assert gain == (7*(8-d), 3*(8-d), 0)[i]
        if d <= 7:
            for n in range(d+1):
                q = d-5
                assert 9*n+7*q <= n*n+2*n*q+20
        if d >= 6:
            # Test all multisets of neighbor degrees remaining after the
            # degree-five exclusion, directly against the deletion floors.
            for row in combinations_with_replacement(range(6, 9), d):
                if sum(row) + FLOORS[33-d] <= 126:
                    assert sum(row) <= 9*d-11
                    checked += 1
            for n in range(d+1):
                assert n*(8-d) <= 7*(8-d)
    print('exterior neighbor profiles', checked)


def bounds():
    print('blanks, doubles, lower and upper at cost 7, residual (cost, lower, upper)')
    for t in range(3, 7):
        u = t+5
        kept = []
        for S in range(5*u, 7*u+1):
            k = 7*u-S
            # Minimize the gain by charging the exterior deficit at rate 3.
            F = 252-S
            gain = max(0, 3*(8*(34-u)-F))
            lower = max(16*t+2*gain-52, (36*t+4*gain-104-t*t+1)//2)
            q = S-5*u
            walk = (20*u + 2*u*q - 9*q)//8
            if k == 7:
                boundary = lower, walk
            if lower > walk:
                continue
            assert k >= 8
            if 2*k > 18:
                continue
            # A five anywhere would add three more units to the cost.
            assert 2*k+3 > 18
            if S < 6*u:
                continue
            outer = (18+8*S-45*u)//2
            kept.append((k, lower, outer))
            # Independently compare the sum over exterior vertices with
            # the demand at their neighbors. M counts both orientations.
            for M in range(S+1):
                cross = S-M
                internal = F-cross
                demand = 8*internal - 7*(8*(34-u)-F) + 6*cross
                assert (demand <= 9*F-11*(34-u)) == (M <= outer)
                assert M < lower or demand > 9*F-11*(34-u)
        assert kept == {3: [(8, 22, 21)], 4: [(9, 24, 22), (8, 30, 26)],
                        5: [(9, 34, 28), (8, 40, 32)],
                        6: [(9, 44, 33), (8, 50, 37)]}[t]
        print(t, u, *boundary, kept)


def census():
    before, after, external = [], [], []
    for e in range(126, 131):
        rows = {(t, p, s) for t, p, s in after_floor39(e)
                if (e != 126 or s+2*t+p <= 76) and s+2*t+p-68 != CASES.get(e)}
        removed = {(t, p, s) for t, p, s in rows if e == 126 and s == 39}
        if e == 126:
            assert removed == {(t, 29-2*t, 39) for t in range(3, 7)}
        before.append(len(rows))
        rows -= removed
        after.append(len(rows))
        external.append(sum(t != 8 or p < 15 or (p == 15 and s >= 42) for t, p, s in rows))
    assert before == [461, 430, 326, 210, 99] and sum(before) == 1526
    assert after == [457, 430, 326, 210, 99] and sum(after) == 1522
    assert external == [451, 423, 321, 208, 99] and sum(external) == 1502
    print('source', after, sum(after), 'with eight-blank exclusions', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    local()
    bounds()
    census()
