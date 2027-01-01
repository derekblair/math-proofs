"""Check scalar and label cases for the complementary-triple exclusions.

Inputs are the closed-deletion floors, the disjoint quad charge (§228),
the two-common-neighbor bound for sixes (§189), and the independence
and private-group bounds (§35). This does not enumerate residual graphs.
"""
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from rounded import after_floor39, rounded

CASES = {126: 8, 127: 9, 128: 8}
FLOORS = {25: 65, 26: 74, 27: 83, 28: 93}


def degrees(e, excess):
    deficit = 272-2*e
    limits = {d: (8*d-e+FLOORS[33-d]+1)//2 for d in range(5, 9)}
    profiles = []
    for a, b in product(range(deficit//3+1), range(deficit//2+1)):
        c = deficit-3*a-2*b
        n = {5: a, 6: b, 7: c, 8: 34-a-b-c}
        if c < 0 or 7*a+2*b > 22*e-2754:
            continue
        slack = sum(k*(d*rounded(d)-limits[d]) for d, k in n.items())
        if slack < 0:
            continue
        for quads in range(min(a, excess//2)+1):
            triples = excess-2*quads
            # Quads and triples use degrees <=5 and <=6. The five neighbors
            # of each quad cost a further 133-e deficits outside both sets.
            if quads+triples <= a+b and 3*quads+2*triples+quads*(133-e) <= deficit:
                profiles.append((n, slack, quads, triples))
    (n, slack, quads, triples), = profiles
    assert quads == n[5] == 0 and n[6] == triples == excess
    # For each degree, bound the number of neighbors among the triples.
    # A single row can spend at most the entire rounded surplus.
    minimum = {}
    for d in n:
        if n[d]:
            minimum[d] = min(row.count(6) for row in combinations_with_replacement(n, d)
                             if all(row.count(j) <= n[j]-(j == d) for j in n)
                             and sum(row) <= e-FLOORS[33-d]
                             and sum(map(rounded, row)) <= limits[d]+slack)
    assert minimum[6] >= 2
    if triples == 8:
        assert minimum[8] >= 1 and (not n[7] or minimum[7] >= 2)
    print('edges', e, 'degrees 5..8', list(n.values()), 'minimum triple neighbors', minimum)
    return n[7]


def blocks(triples, sevens):
    # Each side has at least two copies since only complementary triples
    # can be adjacent. If one side has two, every opposite copy sees both.
    sizes = [(a, b) for a, b in combinations_with_replacement(range(2, 7), 2)
             if a > 2 or b <= 2]
    # Adjoining r copies leaves the private groups on that side at cap 6-r.
    max_order = (0, 2, 5, 8, 13)
    private_min = 34-triples-8-sevens  # at most eight blanks, doubles require sevens
    valid = []
    for k in range(1, triples//4+1):
        for parts in combinations_with_replacement(sizes, k):
            if sum(a+b for a, b in parts) != triples:
                continue
            if all(max_order[6-a]+max_order[6-b] >= private_min for a, b in parts):
                valid.append(parts)
    assert valid == ([((2, 2), (2, 2))] if triples == 8 else [])
    print('triples', triples, 'private minimum', private_min, 'blocks', valid)


def partitions():
    marks = frozenset(range(6))
    sides = [frozenset(t) for t in combinations(marks, 3) if 0 in t]
    count = 0
    for a, b in combinations(sides, 2):
        caps = {i: 4 for i in marks}
        doubles = []
        for x, y in product((a, marks-a), (b, marks-b)):
            # A double sees two triples in distinct blocks, hence lies
            # in the intersection of their opposite sides x and y.
            cell = x & y
            if len(cell) >= 2:
                doubles.append(cell)
                # Four copies plus one private group and all copies of
                # the double are independent and use only x union y.
                for i in cell:
                    caps[i] = 3+len(x | y)-4
        assert sorted(caps.values()) == [3, 3, 3, 3, 4, 4]
        assert len(doubles) == 2 and all(len(c) == 2 for c in doubles)
        for z in range(5):
            for j in range(z+1):
                sizes = [caps[i]-j*(i in doubles[0])-(z-j)*(i in doubles[1]) for i in marks]
                assert sum(sizes)+2*z == 20
        count += 1
    assert count == 45
    print('pairs of complementary partitions', count)


def exterior():
    # Two K2,2 blocks leave 32 contacts. Each exterior vertex sees at
    # most one triple per block by triangle freedom and the common bound.
    contacts = 8*(6-2)
    kept = []
    for t, z in product(range(9), range(5)):
        p = 26-t-z
        # For each side remove the blanks seeing its copies. Adjoining
        # the copies leaves cap four, hence order <=13. Add the two sides.
        assert [h for h in range(t+1) if 2*t-h+p+z <= 2*13] == [t]
        # Blanks and doubles need two contacts, every singleton at least one.
        if 2*(t+z)+p > contacts or p+2*z > 4*3+2*4:
            continue
        kept.append((t, p, z))
    assert kept == [(6, 20, 0)]
    # All four three-vertex groups and two full groups attain their bounds.
    # Three private vertices can miss at most two blanks (§55), while a
    # full group costs at least 2t-4. The blank internal mass is at least six.
    need = 6+2*6+4*(6-2)+2*(2*6-4)
    assert need == 50 > 8*6
    print('exterior (blanks, singletons, doubles)', kept, 'blank cost', need, 'budget', 8*6)


def census():
    before, removed = [], []
    for e in range(126, 131):
        excesses = [s+2*t+p-68 for t, p, s in after_floor39(e)
                    if e != 126 or s+2*t+p-68 <= 8]
        before.append(len(excesses))
        removed.append(excesses.count(CASES.get(e)))
    after = [n-r for n, r in zip(before, removed)]
    assert before == [484, 434, 332, 210, 99]
    assert removed == [23, 4, 6, 0, 0] and sum(after) == 1526
    print('external exclusions', removed, 'remaining by edge count', after, 'total', sum(after))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    for e, excess in CASES.items():
        blocks(excess, degrees(e, excess))
    partitions()
    exterior()
    census()
