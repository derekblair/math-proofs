"""Six blanks and 19 private labels at 39 incidences, without an edge assumption."""
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from complementary_triples import CASES
from rounded import after_floor39


def contacts():
    # Check the original sum over all fifteen sets of four marks.
    marks = set(range(6))
    choices = list(map(set, combinations(marks, 4)))
    for i, j in product(range(5), repeat=2):
        if i+j > 6:
            continue
        copies = sum(set(range(i+j)) <= K for K in choices)
        fees = i*(9-i)//2+j*(9-j)//2
        assert copies+fees == 14+(i-1)*(j-1)
        # 2 J* = blank degree sum - mark contacts - positive load.
        blank_ends = int(i == 0)+int(j == 0)
        hits = i*(j == 0)+j*(i == 0)
        load = max(0, i-1)*(j == 0)+max(0, j-1)*(i == 0)
        weights = max(0, i-1)*max(0, j-1)
        assert 2*((i-1)*(j-1)-weights) == blank_ends-hits-load
    # With a repeated pair, adding both copies leaves at most eight
    # vertices among the two groups and the blanks missed by both.
    charges = []
    for sizes in combinations_with_replacement(range(5), 6):
        if sum(sizes) != 19:
            continue
        rows = sum(8 if g == 4 else 6 for g in sizes)
        for a, b in combinations(sizes, 2):
            contacts = max(0, 6+a+b-8)
            assert rows >= max(38, 50-2*(a+b))
            charges.append(rows+contacts)
    assert (len(charges), min(charges)) == (90, 42)
    base = 2*(520+9*6-14*39)-8*6
    assert base+38 == 46
    # A quad has only two opposite marks and all its positive
    # neighbors carry both. It costs three charges.
    assert base+38+4*3 > 6*((2*5+16-19)//2)+8**2//2
    print('group pairs', len(charges), 'minimum with repetition', min(charges))


def comparison():
    # a,b are numbers of double neighbors, c is the overlap and z
    # the number of unhit doubles. i,j charge degree-six triples.
    separate = []
    joined = []
    for i, j, a, b in product(range(2), range(2), range(8), range(8)):
        for c in range(min(i+j, a, b)+1):
            z = 7-a-b+c
            need = 46+4*(i+j)-4*(a+b)
            if z < 0 or need > 24:
                continue
            assert z <= 1
            top = (7-a)*(2+i)+(7-b)*(2+j)+z*(4+i+j)
            if max(a, b) == 7:
                top = 0
            if c:
                top = min(top, 18+2*z)
            assert top < need
            separate.append(need-top)
        if 2*(a+b)+6+19 > 36:
            continue
        z = 7-a-b
        cross = min(a*(1+j), b*(1+i))
        for repeat in range(2):
            need = 46+4*(i+j+repeat)-4*(a+b+2)
            if need > 24:
                continue
            into = z*(2+2*repeat+i+j)
            # With an edge on the last two vertices, their neighbors
            # in the reached set are disjoint.
            rest = z*z//2+2*into
            if z == 2:
                rest = max(2*into, 2+2*(a+b))
            top = 2*cross+rest
            assert top < need
            joined.append(need-top)
    assert (len(separate), min(separate)) == (75, 1)
    assert (len(joined), min(joined)) == (29, 2)
    print('scalar comparisons and least gaps', (len(separate), min(separate)),
          (len(joined), min(joined)))


def support_graphs():
    # Independent search. Prescribe the two triples' neighborhoods up
    # to a permutation of the seven doubles, then try all edges on the
    # doubles. Use only triangle freedom and common-neighbor limits.
    checked = cases = 0
    survivors = set()
    for i, j, edge in product(range(2), repeat=3):
        q = [i, j]+[2]*7
        for masks in combinations_with_replacement(range(4), 7):
            adj = [2*edge, edge, *masks]
            for z, mask in enumerate(masks, 2):
                for v in range(2):
                    if mask >> v & 1:
                        adj[v] |= 1 << z
            if masks.count(3) > (0 if edge else i+j):
                continue
            if any(adj[v].bit_count() > 5+q[v] for v in (0, 1)):
                continue
            a, b = (adj[v].bit_count()-edge for v in (0, 1))
            if edge and 2*(a+b)+6+19 > 36:
                continue
            need = 23+2*(i+j)-2*(a+b+2*edge)
            if need > 12:
                continue
            cases += 1
            pool = [(x, y) for x, y in combinations(range(2, 9), 2) if not adj[x] & adj[y]]
            for size in range(need, min(12, len(pool))+1):
                for edges in combinations(pool, size):
                    checked += 1
                    rows = adj.copy()
                    for x, y in edges:
                        rows[x] |= 1 << y
                        rows[y] |= 1 << x
                    if any(rows[x] & rows[y] for x, y in edges):
                        continue
                    if any((rows[x] & rows[y]).bit_count() > q[x]+q[y]
                           for x, y in combinations(range(9), 2)):
                        continue
                    survivors.add((i, j, edge, masks, size))
                    # The graph needs a neutral double seeing three or
                    # more reached doubles. Its label must force a repeat.
                    assert edge and not i+j
                    hit = (rows[0] | rows[1]) & ~3
                    assert any(not m and (rows[z] & hit).bit_count() >= 3
                               for z, m in enumerate(masks, 2))
                    assert size < need+2
    assert (cases, checked) == (70, 459682)
    assert survivors == {
        (0, 0, 1, (0,)*(7-a-b)+(1,)*a+(2,)*b, size)
        for a, b, size in [(2, 2, 11), (2, 2, 12), (2, 3, 9), (3, 2, 9)]
    }
    print('neighborhood choices', cases, 'double graphs', checked,
          'surviving choices with edge count', len(survivors))


def labels():
    # For each neutral label try every choice of distinct pairs on
    # either side available to a neighbor. A neutral has at most two
    # common neighbors with each degree-five triple.
    left, right = set(range(3)), set(range(3, 6))
    tested = 0
    for pair in combinations(range(6), 2):
        sides = [list(combinations(K.difference(pair), 2)) for K in (left, right)]
        for a, b in product(range(len(sides[0])+1), range(len(sides[1])+1)):
            for i, j in product(range(2), repeat=2):
                if a <= 2+i and b <= 2+j:
                    tested += comb(len(sides[0]), a)*comb(len(sides[1]), b)
                    assert a+b <= 2+i+j
    assert tested == 324
    print('neutral label and neighbor choices', tested)


def census():
    after, external = [], []
    for e in range(126, 131):
        old = {(t, p, s) for t, p, s in after_floor39(e)
               if (e != 126 or (s >= 40 and s+2*t+p <= 76 and (s != 40 or 2*t+p <= 31)))
               and s+2*t+p-68 != CASES.get(e)}
        removed = {r for r in old if r[0] == 6 and r[1] >= 19 and r[2] == 39}
        assert removed == ({(6, 19, 39)} if e > 126 else set())
        new = old-removed
        after.append(len(new))
        external.append(sum(t != 8 or p < 15 or (p == 15 and s >= 42) for t, p, s in new))
    assert after == [449, 429, 325, 209, 98] and sum(after) == 1510
    assert external == [444, 422, 320, 207, 98] and sum(external) == 1491
    print('source', after, sum(after), 'with external exclusions', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    contacts()
    comparison()
    support_graphs()
    labels()
    census()
