"""Replay the full boundary s=40, 2t+p=32 using the two walk counts."""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from complementary_triples import CASES, FLOORS
from forty_cost import cost, gain
from forty_slots import profiles
from rounded import after_floor39


def vertices():
    kinds = outside = inside = 0
    for d in range(5, 9):
        assert 126-FLOORS[33-d] <= 9*d-11
        for i in range(10-d):
            kinds += 1
            v, q = int(i >= 2), (d-5)*(i >= 2)
            b = 3*(i == 4)+(i == 3 and d == 6)
            assert 7*v <= cost(d)+5*q
            assert 4*v+3*max(i-2, 0) <= cost(d)+2*q+3*b
            assert 24+3*q+2*b <= gain(i, d)+3*d+9*v
        for n in range(d+1):
            outside += 1
            assert 8*n+7*d <= n*d+56
            if d <= 7:
                inside += 1
                q, e = d-5, d-n
                slack = 2*e*d+26+n*n+2*n*q-(12*e+9*n+14*q)
                assert slack == (n-3)*(n-4)+2*(q-1)*(q-2) >= 0
    assert (kinds, outside, inside) == (14, 30, 21)
    print('vertex types', kinds, 'exterior splits', outside, 'support splits', inside)


def quad(t):
    # Relax the bounds by keeping only the total r on the four
    # marks of the quad and the load c on its neighbors in U.
    u, p = t+2, 32-2*t
    minimum = 49-3*u
    for Q, f in product(range(2*u+1), range(35)):
        if Q+8 > 2*u and 4*u+3*f <= 18+2*Q:
            assert 72+3*Q-9*u-2*f >= minimum
    inventory = list(profiles(t, 1))
    assert len(inventory) == (80, 95, 93, 74, 55)[t-4]
    assert not list(profiles(t, 2))
    assert min(g for _, _, g in inventory) == minimum
    gaps = []
    for r, c in product(range(17), range(6)):
        if p+2*c > r+10:
            continue
        contacts = max(6*t, (t-4)*r+48-6*t)
        need = 10*t+contacts+2*minimum-82
        gaps.append(need-((t+3)**2//2+6*c))
    assert min(gaps) == (14, 14, 14, 12, 6)[t-4]
    return len(inventory), min(gaps)


def four(t):
    # Enumerate Q,b without requiring realizability. For the large
    # supports take the largest even M, and round the two upper
    # bounds on w independently. At small supports keep each l.
    u, p = t+2, 32-2*t
    offset = max(16*t-82, (t-4)*p-10-2*t)
    inventory = list(profiles(t, 0))
    assert len(inventory) == (245, 291, 274, 215, 156)[t-4]
    floor = offset+2*min(g for _, _, g in inventory)
    assert floor == (36, 50, 58, 58, 68)[t-4]
    gaps = []
    for Q, b in product(range(2*u+1), range(5)):
        if 7*u > 18+5*Q or 4*u+12 > 18+2*Q+3*b:
            continue
        need = offset+2*(60+3*Q+2*b-9*u)
        assert need >= floor
        if t <= 5:
            M = (20*u+(2*u-9)*Q)//8
            high = max(min(4*l+(u-4)**2//2, M+2*l+(4 if l == 12 else 8))
                       for l in range(4*(u-4)+1))
        else:
            # Directly solve the summed inequalities for each M.
            # V is the degree sum on the far ends of the crossing
            # edges counted from outside. H bounds sum(n²+2nq).
            S = 5*u+Q
            possible = []
            for M in range(0, S+1, 2):
                c = S-M
                V = 9*(252-S)-11*(34-u) - (8*(252-S-c)+7*(252-S)-56*(34-u))
                H = M+2*(u-1)*Q
                fits = 12*c+9*M+14*Q <= 2*V+26*u+H
                assert fits == (6*M <= 18+8*u+u*Q)
                if fits and (Q+8 > 2*u or 6*c <= V):
                    possible.append(M)
            M = max(possible)
            high = min((2*M+5*u+16+3*b)//2, (4*M+4*u+32+4*b)//3)
            # Recheck the projection from the two separate moments,
            # allowing all integer l,k up to the individual caps.
            for l, k in product(range(4*u+1), range(9)):
                if 2*l <= 3*u+b and l+k <= u+8+b and 4*l <= M+2*l+k:
                    assert M+2*l+k <= high
        gaps.append(need-high)
    assert (len(gaps), min(gaps)) == ((32, 2), (32, 1), (33, 4), (34, 1), (34, 1))[t-4]
    return len(inventory), floor, len(gaps), min(gaps)


def census():
    before, after, external = [], [], []
    for e in range(126, 131):
        rows = {(t, p, s) for t, p, s in after_floor39(e)
                if (e != 126 or (s >= 40 and s+2*t+p <= 76 and (s != 40 or 2*t+p <= 32)))
                and s+2*t+p-68 != CASES.get(e)}
        before.append(len(rows))
        if e == 126:
            dropped = {(t, p, s) for t, p, s in rows if s == 40 and 2*t+p > 31}
            assert dropped == {(t, 32-2*t, 40) for t in range(4, 9)}
            rows -= dropped
        after.append(len(rows))
        external.append(sum(t != 8 or p < 15 or (p == 15 and s >= 42) for t, p, s in rows))
    assert sum(before) == 1519
    assert after == [449, 430, 326, 210, 99] and sum(after) == 1514
    assert external == [444, 423, 321, 208, 99] and sum(external) == 1495
    print('source', after, sum(after), 'with eight-blank exclusions', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    vertices()
    print('blanks quad_profiles quad_gap four_profiles floor Q_b_pairs four_gap')
    for t in range(4, 9):
        print(t, *quad(t), *four(t))
    census()
