"""Forty incidences at 131 edges, after the external copy tests.

Read the 25/65 tables and the two 25/66 exceptions to the enlarged
seven-row exclusion. The order-24 placements at 56 and 57 edges
and the 25/66 placement test for two blanks are used from §§729–730.
The numbering proofs and the absence of a copy are separate inputs.
"""
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from endpoint95 import FAMILY
from five_load import MARKS, profiles
from floor_extensions import vertices
from private_rows import PAIRS


def blanks(g):
    """Each independent quadruple in increasing order, by remaining blanks."""
    full = (1 << len(g))-1
    counts = Counter()

    def visit(left, union, need):
        while left.bit_count() >= need:
            bit = left & -left
            left ^= bit
            row = g[bit.bit_length()-1]
            if need == 1:
                counts[len(g)-4-(union | row).bit_count()] += 1
            else:
                visit(left & ~row, union | row, need-1)

    visit(full, 0, 4)
    return counts


def placements():
    # A star with four leaves and their common center leaves no blanks.
    assert blanks((30, 1, 1, 1, 1)) == {0: 1}
    for e, name, indices, total, low in (
            (65, 'outer', set(range(396)), 1069478, 4),
            (66, 'table', {19166, 19167}, 5280, 5)):
        seen = set()
        hist = Counter()
        pattern = rf'def {name}(\d+) : Good \w+ :=\s*⟨\[([\d, ]+)\]'
        for source in sorted(FAMILY.glob(f'RamseyLocal{e}Spoke[0-9]*.lean')):
            for index, raw in re.findall(pattern, source.read_text()):
                i = int(index)
                if i not in indices:
                    continue
                assert i not in seen
                seen.add(i)
                g = tuple(map(int, raw.split(',')))
                assert len(g) == 25 and sum(m.bit_count() for m in g) == 2*e
                for j, row in enumerate(g):
                    assert not row >> j & 1
                    assert all(g[k] >> j & 1 and not g[k] & row for k in vertices(row))
                hist.update(blanks(g))
        assert seen == indices and sum(hist.values()) == total and min(hist) == low
        print('edges, tables, independent quadruples, least blanks', e, len(seen), total, low)


def gain(t, groups, labels):
    """Use only the floors described in the paper, summing over all pairs."""
    rows = [set(j for j, m in enumerate(labels) if m >> a & 1) for a in MARKS]
    sizes = [g+len(r) for g, r in zip(groups, rows, strict=True)]
    assert 6 <= min(sizes) <= max(sizes) <= 8 and sum(sizes) == 40
    if t == 2:
        assert min(groups) == 4 and len(set(labels)) == 8
        assert all(m.bit_count() == 2 for m in labels)
    result = 0
    for a, b in PAIRS:
        n = 38-groups[a]-groups[b]-len(rows[a] | rows[b])
        first = min(sizes[a], sizes[b])
        assert 22 <= n <= 28
        floor = (42, 49, 56, 65, 74, 84, 93)[n-22]
        if n == 24 and t == 2:
            floor = 58  # §730
        if n == 25:
            floor = 67 if first == 6 or t == 2 else 66  # placements and §§721,729
        if n == 26:
            floor = {6: 76, 7: 74, 8: 73}[first]
        result += floor-(9*n-160)
    return result


def bounds(t, p, sizes, least):
    # Each spare unit reduces the lower bound by the number of row
    # pairs meeting its label, less the lost contribution to sum(i*d).
    base = 131+15*(342-171-160)-8*p-sum(i*(9-i) for i in sizes)
    assert base == (2*p-50 if t == 3 else -8)
    cost = [15-(6-i)*(5-i)//2-i for i in range(3)]
    assert cost == [0, 4, 7]
    triples = sizes.count(3)
    for r in range(5-t):
        if triples+r > 2:  # §862
            continue
        # Include a possible extra six when both spare units are on
        # the same blank or private vertex. Every member of T has a
        # neighbor there. The sixes have internal degree sum k.
        possible = []
        for b in range(triples+r, min(2, triples+r+(t == 2 and r == 0))+1):
            for m in range(10-b, 23-4*b):
                if m % 2:
                    continue
                for k in range(b, 6*b+1):
                    if m+k > 22-4*b or m-k < 10-2*b:
                        continue
                    assert m <= (22, 16, 12)[b] and m//2+k <= (11, 11, 9)[b]
                    # Count the edges once, the incidences at triples
                    # once more and a triple-triple edge once more.
                    extra = k-r if triples else 0
                    possible.append(m//2+extra+(triples == 2))
        for a in range(5-t-r):
            need = base+least-a*cost[1]-r*cost[2]
            # Use the sharper bound when all blanks have degree eight and no unit
            # of loss lies outside Z, or just one at three blanks.
            meets = a+r == 4-t and (a == 0 or t == 3)
            upper = max(possible)+t*t//4-(t if meets else 0)
            assert need > upper
            print('  private spares, double spares, H+J lower, upper', a, r, need, upper)


def check():
    # With s=40, §863 and p≤24 give just these profiles at 2–3 blanks.
    expected = {(2, 24): (188, 29), (3, 22): (857, 21),
                (3, 23): (736, 20), (3, 24): (737, 19)}
    assert set(expected) == {(t, p) for t in range(4) for p in range(25)
                             if 68 <= 40+2*t+p <= 70}
    for (t, p), want in expected.items():
        triples = 40+2*t+p-68
        sizes = (3,)*triples+(2,)*(34-t-p-triples)
        assert sum(sizes)+p == 40
        assert 8*(t+p)+sum(9-i for i in sizes)-262 == 4-t
        hist = Counter(gain(t, groups, labels)
                       for groups in combinations_with_replacement(range(5), 6)
                       if sum(groups) == p for labels in profiles(groups, sizes))
        assert (sum(hist.values()), min(hist)) == want
        print('blanks, private, inventories, minimum gain', t, p, *want)
        bounds(t, p, sizes, min(hist))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    placements()
    check()
