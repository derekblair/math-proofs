"""Cross-check the seven-blank walk counts and eight-blank private groups."""
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from budget_rows import FAMILY
from count_triples import triples
from deep_tests import CUTOFF, nine
from mark_sums import margin


def charge():
    for i, d in product(range(7), range(5, 9)):
        if d+i <= 9:
            q = 3*(i == 4) + (i == 3 and d == 6)
            value = (9-i)*comb(6-i, 2) + d*(i*(9-i)//2 - 7)
            assert value >= 70 + 9*(i == 0) - 14*i + 2*q
    need = 34*70 - 15*(160-4*9) + 9*7 - 14*39 - 7
    assert need == 30 and 39+7-34 == 12
    assert 3*5 + 9**2//4 < need+2*3
    assert 12**2//4 < need+2*4
    for d, n in product(range(8), repeat=2):
        assert CUTOFF[8-d]+14*d <= d*d+54
        assert 3*n <= n*n+2 and 5*n <= n*n+6
        assert 2*d+21*n <= 2*n*d+14+7*n*n


def scalar_bound(r):
    # Maximize the ordered weight less the surcharge, using only the
    # displayed linear inequalities. Evenness is not needed.
    u = 12-r
    upper = 0
    for b in range(4):
        for links in range(5*r+b+1):
            s = links+2*(r-1)*b
            p = (u-1)*(2*r+b)-links
            if 3*links > s+2*u or 5*links > s+6*u:
                continue
            mass = min(u*(u+19)//7, (2*p+14*u+7*s-21*links)//2)
            upper = max(upper, mass+2*links+r*r//2-4*b)
    return upper


def distributions(r):
    # Independently choose the multiset of degrees n into T. Start at
    # d=n, then spend the mixed moment on the cheapest increments first.
    # This maximizes sum d without using the three local inequalities.
    u = 12-r
    upper = 0
    for ns in combinations_with_replacement(range(r+1), u):
        links, square = sum(ns), sum(n*n for n in ns)
        for b in range(min(r, 3)+1):
            if links > 5*r+b or square-links > 2*(r-1)*b:
                continue
            budget = (u-1)*(2*r+b)-links-square
            if budget < 0:
                continue
            mass = links
            for n in ns:
                add = min(7-n, budget//n) if n else 7
                mass += add
                budget -= n*add
            mass = min(mass, u*(u+19)//7)
            upper = max(upper, mass+2*links+r*r//2-4*b)
    return upper


def walks():
    bounds = [scalar_bound(r) for r in range(7)]
    independent = [distributions(r) for r in range(7)]
    assert bounds == [53, 57, 59, 58, 58, 58, 59]
    assert all(a <= b < 60 for a, b in zip(independent, bounds))
    print('adjusted ordered weight by triple count', bounds, 'by degree multisets', independent)


def seven_graphs():
    # Inspect all labeled seven-vertex graphs with at most seven edges.
    edges = list(combinations(range(7), 2))
    fours = [sum(1 << i for i in group) for group in combinations(range(7), 4)]
    total = 0
    counts = [0]*8
    for size in range(8):
        for graph in combinations(edges, size):
            total += 1
            rows = [0]*7
            for i, j in graph:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
            if any(rows[i] & rows[j] for i, j in graph):
                continue
            if any(all(not (mask & m) for i, m in enumerate(rows) if mask >> i & 1)
                   for mask in fours):
                continue
            counts[size] += 1
            assert sum(m.bit_count() >= 3 for m in rows) <= 1
    assert total == sum(comb(21, k) for k in range(8))
    assert not any(counts[:6]) and all(counts[6:])
    assert 12+7+2*10+3*6 > 56
    print('seven-vertex graphs', total, 'passing both caps by edge count', counts)


def contacts():
    # Enumerate every neighborhood of each of g independent private
    # vertices in the ten-edge graph. Repeated neighborhoods are legal.
    src = (FAMILY/'RamseyTightOrders.lean').read_text()
    rows = tuple(map(int, src.split('def tight8', 1)[1].split('[', 1)[1].split(']', 1)[0].split(',')))
    assert len(rows) == 8 and sum(m.bit_count() for m in rows) == 20
    low = sum(1 << i for i, m in enumerate(rows) if m.bit_count() == 2)
    assert low.bit_count() == 4
    free = [mask for mask in range(256) if all(not (mask & m)
            for i, m in enumerate(rows) if mask >> i & 1)]
    assert max(map(int.bit_count, free)) == 3
    assert all(m in free for m in rows)
    counts, minima = [], []
    for g in range(5):
        costs = []
        for group in combinations_with_replacement(free, g):
            if any(mask.bit_count()+sum(not (mask & m) for m in group) > 4 for mask in free):
                continue
            cost = sum(m.bit_count()+(m & low).bit_count() for m in group)
            assert 17*g <= 2*cost+28
            costs.append(cost)
        counts.append(len(costs))
        minima.append(min(costs))
    assert minima == [0, 0, 4, 12, 20]
    assert 2*((64-20-8)+(32-8-4))+5*28 < 17*15
    print('private group patterns', counts, 'minimum doubled costs', minima)


def remaining():
    rows = []
    for e in range(126, 131):
        old = [(t, p, s) for t, p, s in triples(e) if s >= 39 and
               margin(e, t, p, s) >= 0 and margin(e, t, p, s)+4*t-t*t >= 0 and
               nine(e, t, p, s) and not (t == 8 and s == 39)]
        seven = [p for t, p, s in old if t == 7 and s == 39]
        twenty = [(p, s) for t, p, s in old if t == 7 and p > 19 and s > 39]
        eight = [(p, s) for t, p, s in old if t == 8 and p > 16]
        assert sorted(seven) == list(range(15, 21 if e < 130 else 19))
        assert sorted(twenty) == list(product((20,), range(40, 300-2*e)))
        assert sorted(eight) == list(product((17, 18), range(40, 299-2*e)))
        new = [(t, p, s) for t, p, s in old if (t < 7 or s >= 40) and
               (t != 7 or p <= 19) and (t != 8 or p <= 16)]
        assert len(new)+len(seven)+len(twenty)+len(eight) == len(old)
        rows.append((e, len(old), len(seven), len(twenty), len(eight), len(new)))
    assert [r[-1] for r in rows] == [570, 482, 358, 222, 105]
    assert sum(r[1]-r[-1] for r in rows) == 80
    print('edges, prior triples, walks, seven private, eight private, remaining', rows)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    charge()
    walks()
    seven_graphs()
    contacts()
    remaining()
