"""Exclude the marked 27/85 blank using only triples of private groups.

Assume §966 on the unmarked vertices, four independent marks of degree
seven, four private vertices per mark, one double per pair and a single
blank z. Assume the §253 matchings, the nonnegative gaps of §254 and
triangle freedom and independence cap seven. No join on four groups,
26-vertex layout, or budget on a second restoration is used.

Select the neighbors of z. Every private group is hit: otherwise z, the
four in that group and the other three marks give a free eight.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import short_pockets as p


def rows(h, i, row):
    """Select a nonempty subset from each group independent of all earlier choices."""
    if i == 3:
        yield row
        return
    for t in range(1, 16):
        if not any(h[4*i+j] & row for j in range(4) if t >> j & 1):
            yield from rows(h, i+1, row | (t << (4*i)))


def zero():
    """At gap zero, at least two doubles of this triple must see z.

    As in §254 normalize two matchings. The third is a derangement up to
    conjugation. The three doubles are independent, each with a nonempty
    mask on just its opposite group. The sum y of mask sizes is at least
    four, since the missed privates have cap three. Thus x=24-2y is 12,
    14 or 16 at equality. Include negative gaps as a check. For each independent set in the original three matchings,
    tabulate all mask triples forbidden if that set remains independent.
    Sets of size below four cannot violate cap six with three doubles.
    """
    counts = Counter()
    for perm in ((1, 2, 3, 0), (1, 0, 3, 2)):
        base = p.matchings(perm)
        possible = [(i, j) for i, j in combinations(range(12), 2)
                    if i//4 != j//4 and not base[i] >> j & 1 and not base[i] & base[j]]
        for x in range(12, 17):
            contacts = [a for a in product(*(range(t, 16*t, t) for t in (1, 16, 256)))
                        if 8 <= 2*sum(map(int.bit_count, a)) <= 24-x]
            tests = []
            for s in p.independent_masks(base):
                edges = [(i, j) for i, j in possible if s >> i & 1 and s >> j & 1]
                bad = sum(1 << u for u, a in enumerate(contacts)
                          if s.bit_count() + sum(not m & s for m in a) > 6)
                tests.append((bad, edges))
            tests.sort(key=lambda t: t[0].bit_count(), reverse=True)
            for g in p.add_edges(base, possible, x-12):
                counts['graphs', x] += 1
                pool = (1 << len(contacts))-1
                for bad, edges in tests:
                    if pool & bad and not any(g[i] >> j & 1 for i, j in edges):
                        pool &= ~bad
                        if not pool:
                            break
                while pool:
                    low = pool & -pool
                    pool ^= low
                    h = g + list(contacts[low.bit_length()-1])
                    for j in range(12, 15):
                        for i in range(12):
                            if h[j] >> i & 1:
                                h[i] |= 1 << j
                    assert p.triangle_free(h) and p.within_cap(h, 6)
                    assert x + 2*sum(map(int.bit_count, h[12:])) == 24
                    counts['records', x] += 1
                    sixes = [s for s in p.independent_masks(h) if s.bit_count() == 6]
                    # A missed six joins z and the omitted mark.
                    for v in [0] + [1 << j for j in range(12, 15)]:
                        for row in rows(h, 0, v):
                            counts['rows', x] += 1
                            assert any(not s & row for s in sixes)
    print('private edges, graphs, zero-gap records, rows with at most one double, passes')
    for x, expected in [(12, (2, 4, 1068)), (13, (48, 0, 0)), (14, (504, 48, 10272)),
                        (15, (3036, 0, 0)), (16, (11568, 48, 7728))]:
        data = tuple(counts[key, x] for key in ('graphs', 'records', 'rows'))
        assert data == expected
        print(x, *data, 0)


def costs():
    """Reverse the loads as in §966. The total credit minus 23*4 is
    5*19+1-92=4. Spend this on R (double loss), the following point
    costs and the excesses load+[degree=5]-4, all nonnegative.
    """
    assert 27*7-2*85 == 19 and 5*19+1-23*4 == 4
    for r in (0, 1, 2):
        vals = [(5-d+r-(r == 2))*(7-d)+(r == 0)-(d == 5) for d in range(4, 8)]
        assert vals == ([4, 0, 0, 1] if not r else [6, 1, 0, 0])
    # Hence no unmarked four other than z. Also R is bounded as below.
    return {4: 0, 5: 4, 6: 4, 7: 3}


def candidates():
    """Count x_ij, the edges joining private groups i,j. Each has a
    matching. If both groups have one selected member and ij is not
    selected, a matching alone loses two edges on removing the two
    (they are nonadjacent), leaving a free four. Adjoin ij, z and the
    two unused marks. Thus this relation requires an extra edge.

    Write k for complementary double edges, C for selected doubles,
    b for the selected private counts, R for double loss. The doubles
    send 30-R-2k-|C| edges to privates. Therefore sum x_ij equals
    85-28-d-k-(30-R-2k-|C|). Gaps sum to 2*(85-d-76-k).
    """
    for d, limit in costs().items():
        for b in combinations_with_replacement(range(1, 5), 4):
            if sum(b) > d:
                continue
            for C in combinations(p.PAIRS, d-sum(b)):
                lower = [4+int(b[i] == b[j] == 1 and (i, j) not in C) for i, j in p.PAIRS]
                for k, R in product(range(4), range(limit+1)):
                    extra = 27+R+k-sum(b)-sum(lower)
                    if extra < 0:
                        continue
                    for bumps in combinations_with_replacement(p.PAIRS, extra):
                        x = {pair: n+bumps.count(pair) for pair, n in zip(p.PAIRS, lower)}
                        needed = 0
                        for triple in p.TRIPLES:
                            pairs = list(combinations(triple, 2))
                            # The gap has the parity of the private edge sum.
                            if sum(x[a] for a in pairs) % 2:
                                needed += 1
                            elif sum(a in C for a in pairs) < 2:
                                needed += 2
                        if needed <= 2*(9-d-k):
                            yield d, b, C, k, R, x


def five(b, C, R):
    """There are P5+R-1 private sevens since private loss is 17-R.
    At z, selected sevens number 2+q-e for q selected fives and excess e.
    At most one private seven remains unselected. Every selected private
    sees z of loss two and all three other groups. With no unselected
    seven this forces five excess units. With just one, its own group's
    selected member cannot see it and needs an excess unit, with none left.
    """
    assert sum(b) == 5 and not C
    for P5 in range(5-R):
        for q, e in product(range(P5+1), range(5-R-P5)):
            outside = P5+R-1-(2+q-e)
            if outside < 0:
                continue
            assert outside <= 1
            assert 4-R-P5-e < (1 if outside else 5)


def six(b, C, R, x):
    """R=4 spends all four units. Every unmarked degree is six or
    seven, each load four. Exactly two private and two double sevens
    occur. Two sevens see z. Each private of degree j sees j-5 unmarked
    sevens, and a double sees j-6. In particular no low double touches
    any seven outside the marks.
    """
    assert R == 4 and len(C) <= 1 and sum(b) == 6-len(C)
    assert 16-(19-1-R) == 6-R == 2
    # If both unselected sevens are doubles, each group has to miss
    # at least one of their labels: each selected private needs a seven
    # outside N(z). Then the labels cover every group and no selected
    # private seven can meet both.
    for a, u in combinations(p.PAIRS, 2):
        if all(i not in a or i not in u for i in range(4)):
            assert not any(i not in a and i not in u for i in range(4))
    if not C:
        return

    # In the short argument of Section 1000 neither y nor H can lie
    # in the last group. All three relations to it are matchings.
    assert b == (1, 1, 1, 2) and all(x[i, 3] == 4 for i in range(3))
    # Otherwise the selected sevens are a private y and a double, the
    # unselected ones a private H and a double D. Then y meets H and D.
    # H misses D by triangle freedom and needs both selected sevens.
    # Hence y sees four private vertices and H sees five. For a fixed
    # private vertex the matching reserves three edges for other vertices.
    def room(a, i):
        return 0 if a == i else x[min(a, i), max(a, i)]-3

    for y, H in product(range(4), repeat=2):
        if y == H or H in C[0]:
            continue
        if sum(room(y, i) for i in range(4)) < 4 or sum(room(H, i) for i in range(4)) < 5:
            continue
        for D in p.PAIRS:
            if y in D or D in C:
                continue
            # Every selected private in either group of D needs H.
            # One such group does not have enough edges to H.
            assert any(room(H, i) < b[i] for i in D)


def main():
    zero()
    counts = Counter()
    for d, b, C, k, R, x in candidates():
        counts[d, k, R] += 1
        if d == 5:
            five(b, C, R)
        else:
            assert d == 6
            six(b, C, R, x)
    assert counts == {(5, 1, 4): 1, (5, 2, 3): 1, (6, 0, 4): 4, (6, 1, 4): 7}
    print('blank degree, pair edges, double loss, scalar candidates, passes')
    for key, n in sorted(counts.items()):
        print(*key, n, 0)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit('usage: python3 -IB blank111.py')
    main()
