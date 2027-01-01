"""Local prices at 130 edges assuming neighbor loss at least two.

The last step assumes the strengthened floor at 25/66. This script
checks arithmetic and scalar counts, not the graph covers.
"""
from ast import literal_eval
from itertools import combinations_with_replacement, product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from joint_limits import current


def prices():
    rows = lifts = support = one = zero = 0
    tight = set()
    for d in range(5, 9):
        loss = 8-d
        for i in range(10-d):
            q, excess = max(0, i-1), max(0, i-2)
            spare = loss-q
            gain = (7*loss, 3*loss, 0, 2*(d-5), 6)[i]
            assert gain == ((9-i)*comb(6-i, 2) + d*(i*(9-i)//2-7)
                            + 14*i-70-9*(i == 0))
            rows += 1
            cost = loss*(loss-1)+2*gain
            for u in range(2, 3*d+1):
                for z in range(min(u, 5 if i == 4 else u)+1):
                    assert q*z+8*excess+4*spare <= 2*q+2*(u-2)+2*cost-2*gain
                    lifts += 1
            for n in range(1, 9):
                paid = cost+n*spare
                if (i, d, n) != (3, 5, 1):
                    assert paid >= 6*excess+2*spare
                    support += 1
                if i <= 3 and (i != 3 or n <= 5):
                    due = 3*spare+(i == 3)*(1+n)
                    assert paid >= due
                    if paid == due and (i == 3 or spare):
                        tight.add((i, d, n))
                    one += 1
                if i <= 2:
                    assert paid >= 3*spare
                    zero += 1
    assert (rows, lifts, support, one, zero) == (14, 2752, 111, 98, 88)
    assert tight == {(2, 6, 1), (3, 6, 5)}
    print('rows, lifts, support, one, zero', rows, lifts, support, one, zero)
    print('equality at a spare or triple', sorted(tight))


def pairs():
    # Ordered row lengths. A missed pair here means a disjoint six and eight.
    checks = 0
    for a, b in product(range(6, 9), repeat=2):
        for common in range(min(a, b)+1):
            order = 38-a-b+common
            if order > 28:
                continue
            floor = (42, 49, 56, 65, 74, 84, 93)[order-22]
            if min(a, b) == 6 and order in (25, 26):
                floor = 67 if order == 25 else 76
            bonus = floor+160-9*order
            penalty = (a == b == 8 and order == 26)
            miss = min(a, b) == 6 and max(a, b) == 8 and not common
            charges = 4*(min(a, b) > 6)+2*(a == b == 6)+4*miss+2*(a == b == 8)
            assert 4+2*penalty <= 2*bonus+common+charges
            checks += 1
    net = {}
    for lengths in combinations_with_replacement(range(6, 9), 6):
        if sum(lengths) != 40:
            continue
        long = sum(a > 6 for a in lengths)
        tall = lengths.count(8)
        charges = 4*comb(long, 2)+2*comb(6-long, 2)+4*tall+2*comb(tall, 2)
        # Eleven doubles, no larger label, hence eleven pair intersections.
        net[long, tall] = (4*15-11-charges+1)//2
    assert net == {(4, 0): 12, (3, 1): 14, (2, 2): 12}
    print('ordered pair cases', checks, 'net floors', sorted(net.items()))
    return min(net.values())


def census(bonus):
    old = {(t, p, s) for t, p, s in current(130) if s >= 40 and (s > 41 or t <= 5)}
    removed = {z for z in old if z[0] == 5 and z[2] == 40}
    assert removed == {(5, p, 40) for p in range(18, 23)}
    assert len(old) == 78 and len(old-removed) == 73
    # Compare w-2G at W=11. A blank sees at least two loss units.
    blank = 2*5-3*(12-11)
    def lower(net, mass):
        return 1040+18*5+2*(net+blank)-28*40-mass
    assert 6*11-16-8*3 < lower(9, 12)
    # Two triples among nine positives. Their neighborhoods are disjoint
    # on an edge and intersect in at most two otherwise.
    extra = max(10, 9+2, (9-2)+2)
    assert 7*12-2*(34-9)-6*2-2+extra < lower(9, 10)
    assert 7*12-2*(34-10)-3-1 == lower(9, 10) == 32
    assert blank == 7 and 10-blank == 3 and 3+(5-1) > 3+3
    assert 7*12-2*(34-11)-3 < lower(bonus, 12) == 36
    saturated = {z for z in old-removed if z[0]+z[2] == 46
                 and 2*z[0]+z[1]+z[2] >= 73}
    assert saturated == {(3, 24, 43), (4, 23, 42), (5, 22, 41), (4, 24, 42)}
    print('130 edges', len(old), 'removed', sorted(removed), 'retained', len(old-removed))


def endpoint():
    # Follow endpoint_gain.py through the incidence restriction in §743.
    # The exclusions here use §§744–747 and the separate placement tests.
    source = Path(__file__).resolve().parents[3]/'lean/MathProofs/Erdos151/RamseyEndpointLists.lean'
    rows = literal_eval(source.read_text().split('def at131 : List Counts :=')[1]
                        .split('def at132')[0].strip())
    source_list = {(t, p, s) for t, p, s in rows if t < 6 and s >= 40}
    previous = source_list - {(4, 23, 40), (4, 24, 40)}
    removed = {z for z in previous if z[0] == 4}
    assert removed == {(4, p, 40) for p in (20, 21, 22)}
    assert len(source_list) == 22 and len(previous) == 20 and len(previous-removed) == 17
    print('131 edges', len(previous), 'removed', sorted(removed), 'retained', len(previous-removed))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    prices()
    census(pairs())
    endpoint()
