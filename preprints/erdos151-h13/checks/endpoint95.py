"""Four blanks at 131 edges. An eight must leave at most 68 edges.

Check the two exceptional tables of §721 and the scalar inequalities.
The extension result on any resulting 25-vertex cut is separate.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut65 import FAMILY
from mark_sums import charge, copies


def placements(g):
    """Count all independent quadruples by blank and private counts."""
    result = Counter()
    for choice in combinations(range(len(g)), 4):
        marks = sum(1 << j for j in choice)
        union = twice = 0
        for i in choice:
            if g[i] & marks:
                break
            twice |= g[i] & union
            union |= g[i]
        else:
            result[len(g)-4-union.bit_count(), (union ^ twice).bit_count()] += 1
    return result


def tables():
    control = [0]*25
    for i in range(4):
        for j in list(range(4+4*i, 8+4*i))+[20]:
            control[i] |= 1 << j
            control[j] |= 1 << i
    assert placements(control)[4, 16]
    targets = {19166, 19167}
    seen = set()
    for path in sorted(FAMILY.glob('RamseyLocal66Spoke[0-9]*.lean')):
        for ix, raw in re.findall(r'def table(\d+) : Good Test66 :=\s*⟨\[([\d, ]+)\]',
                                  path.read_text()):
            if int(ix) not in targets:
                continue
            g = tuple(map(int, raw.split(',')))
            assert len(g) == 25 and sum(x.bit_count() for x in g) == 132
            assert int(ix) not in seen
            seen.add(int(ix))
            hist = placements(g)
            four = sum(v for (t, p), v in hist.items() if t == 4)

            assert four == 0
            print('table, quadruples, four blanks', ix, sum(hist.values()), four)
    assert seen == targets


def bonus(a, b, hits):
    n = 38-a-b+hits
    assert 22 <= n <= 28
    floor = (42, 49, 56, 65, 74, 84, 93)[n-22]
    if a == 6 and n in (25, 26):
        floor += 2
    if a == 8 and n == 26:
        floor -= 1
    return floor+160-9*n


def gains(k):
    # A pair of sixes gains at least one, two longer rows lose
    # at most one and then only if they are both eights.
    for a, b in combinations_with_replacement(range(6, 9), 2):
        if a == 6 and b > 6:
            continue
        for x in range(a+b-9):
            assert bonus(a, b, x) >= (a == 6)-(a == 8)
    for lengths in combinations_with_replacement(range(6, 9), 6):
        if sum(lengths) != 40:
            continue
        six = lengths.count(6)
        eight = lengths.count(8)
        base = six*(six-1)//2-eight*(eight-1)//2
        # Use only total mixed intersection and the miss limit at each eight.
        costs = {0: base}
        for b in lengths[six:]:
            options = {}
            for hits in product(range(b-3), repeat=six):
                if b == 8 and hits.count(0) > 1:
                    continue
                h = sum(hits)
                v = sum(bonus(6, b, x) for x in hits)
                options[h] = min(options.get(h, v), v)
            updated = {}
            for h, value in costs.items():
                for i, delta in options.items():
                    if h+i <= k:
                        updated[h+i] = min(updated.get(h+i, 100), value+delta)
            costs = updated
        low = min(costs.values())
        print('lengths, least net gain', ''.join(map(str, lengths)), low)
        assert low >= 12


def ledger():
    # q=8-d under saturation. An i-set contributes at most floor(i²/4)
    # to the intersection sum across any bipartition of the marks.
    for i in range(5):
        d = min(8, 9-i)
        q = 8-d
        gain = (9-i)*copies(i)+d*charge(i)+14*i-70-9*(i == 0)-7*d
        assert gain >= 2*max(0, q-1)
        assert max(j*(i-j) for j in range(i+1)) == q+(i == 4)
    for p in range(20, 25):
        excess = p-20
        for fours in range(excess//2+1):
            if fours and p >= 23:  # §694
                continue
            assert 10+fours <= 11
            triples = excess-2*fours
            doubles = 10-2*triples-3*fours
            assert doubles+triples+fours == 30-p
            total = 7*doubles+12*triples+15*fours
            assert total <= 70-2*excess
            # Assume every eight has neighbor loss at least two.
            high = total-2*(4+p)+8*excess
            low = 1040+18*4+2*(2*excess+12+8)-28*40-8
            assert high <= 22+4*excess < 24+4*excess == low
    print('p from 20 to 24: incompatible bounds on twice the weighted edge sum')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    tables()
    ledger()
    gains(11)
