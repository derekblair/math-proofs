"""Replay the degree-deficit and private-group cuts on the long-row counts."""
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from count_triples import triples
from deep_tests import nine
from mark_sums import margin


def local_bounds():
    # Cap-seven edge floors after deleting one closed neighborhood.
    floors = {25: 65, 26: 74, 27: 83, 28: 93}
    for i, d in product(range(5), range(5, 9)):
        if d+i > 9:
            continue
        blank, single, quad = i == 0, i == 1, i == 4
        assert i+3*blank+2*single <= 3+quad
        deficit = (8-d) if i <= 2 else 0
        assert deficit+d+2*i+4*blank+2*single <= 12+quad
        surplus = 2*(floors[33-d]+d*d)-12*d-162
        below_seven = max(0, 7-d) if i <= 2 else 0
        assert surplus >= 4*max(0, i-2)+6*quad+4*below_seven
        if i != 2:
            copies = comb(6-i, 2)
            fee = (10-i)*copies+d*i*(9-i)//2+9*(9-d-i-blank)
            assert fee >= 132+18*blank+9*single-19*i+5*deficit
    for degrees in combinations_with_replacement(range(5, 9), 5):
        # Even at the smallest allowable e, the five neighbors pay both costs.
        e = floors[28]+sum(degrees)
        for cap in (7, 8):
            assert sum(max(0, cap-d) for d in degrees) >= 93+5*cap-e
    for n, charge in product(range(9), range(2)):
        assert 3*n+2*charge <= n*n+2+2*n*charge


def five_full():
    # The blanks and six full groups exhaust the budget. Two copies of a
    # triple leave the blanks and its three groups at independence cap four.
    assert 4+6*(2*5-4) == 8*5
    assert 5+3*4 > 13
    labels = [sum(1 << i for i in subset) for subset in combinations(range(6), 3)]
    maxima = []
    for q in range(6):
        # Quads have no positive neighbors. Allow every complementary edge
        # among the remaining distinct triples, in both orientations.
        upper = max(8*sum(not (a & b) for a, b in combinations(pattern, 2))
                    for pattern in combinations(labels, 5-q))
        maxima.append(upper)
        assert upper <= 20
        s = 39+q
        for e in range(126, 132):
            if q == 0:
                need = 2*(520+9*5-14*s)-(28-24)
            else:
                # The first quad pays 133-e and each further quad at least two.
                deficit = 133-e+2*(q-1)
                assert deficit <= q*(133-e)
                fees = 34*132+18*5+9*24+5*deficit+9*(2*e+5)-10*s-34*81
                need = 2*(fees-15*(187-4*10)-14*e)-(28-24)
            assert need > 20
    assert maxima == [16, 16, 8, 8, 0, 0]
    print('five blanks, full groups, maximum ordered weights by quad count', maxima)


def graphs(size):
    """Every labeled triangle-free graph, as neighbor masks."""
    edges = list(combinations(range(size), 2))
    for code in range(1 << len(edges)):
        rows = [0]*size
        for k, (i, j) in enumerate(edges):
            if code >> k & 1:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
        if all(not (rows[i] & rows[j]) for i, j in edges if rows[i] >> j & 1):
            yield rows


def walks():
    # A vertex can be outside T, in T with no charge, or in T with one.
    # Test the moment for arbitrary middle sets, then the link bound for U ⊇ T.
    moments = bounds = 0
    for size in (4, 5):
        sets = [tuple(i for i in range(size) if mask >> i & 1) for mask in range(1 << size)]
        for rows in graphs(size):
            for q in product((-1, 0, 1), repeat=size):
                t = sum(1 << i for i in range(size) if q[i] >= 0)
                pairs = combinations(sets[t], 2)
                if any((rows[i] & rows[j]).bit_count() > q[i]+q[j] for i, j in pairs):
                    continue
                n = [(row & t).bit_count() for row in rows]
                r = len(sets[t])
                b = q.count(1)
                saved = sum(n[i]*q[i] for i in sets[t])
                for u, vertices in enumerate(sets):
                    links = sum((rows[i] & u).bit_count() for i in sets[t])
                    square = sum(n[i]**2 for i in vertices)
                    assert square+2*b+2*saved <= links+2*r*b
                    moments += 1
                    if t & u == t:
                        assert links+2*b <= len(vertices)+r*b
                        bounds += 1
    assert (moments, bounds) == (2125664, 330351)
    print('walk moments', moments, 'link bounds', bounds)


def five_shortfall():
    # Four triples followed by two doubles.
    weights = (2, 2, 2, 2, 1, 1)
    triangle_free = bounded = 0
    maxima = [0]*5
    for rows in graphs(6):
        triangle_free += 1
        loads = [sum(w for j, w in enumerate(weights) if row >> j & 1) for row in rows]
        if max(loads[:4]) > 4:
            continue
        bounded += 1
        links = sum(row.bit_count() for row in rows[:4])
        ordered = sum(w*load for w, load in zip(weights, loads))
        assert ordered == 4*links+2*((rows[4] >> 5) & 1)
        for b in range(5):
            if links <= 6+2*b:
                assert ordered < 33+4*b
                maxima[b] = max(maxima[b], ordered)
    assert (triangle_free, bounded) == (5789, 3367)
    assert maxima == [26, 34, 40, 40, 40]
    print('six-vertex graphs', 1 << comb(6, 2), 'triangle-free', triangle_free,
          'triple loads at most four', bounded, 'maximum ordered weights by charge', maxima)


def at_39():
    for t, p in ((5, 23), (6, 20), (6, 21)):
        weight = 39+t-34
        support = 34-t-p
        # The directed bound charges one extra contact per full group at
        # five blanks and two at six. At least p-18 groups are full.
        allowance = 8*t-6*t-(t-4)*(p-18)
        need = 2*(520+9*t-14*39)-allowance
        assert need == (33 if t == 5 else 8+2*p)
        # A quad has load at most three and costs at least three charges.
        assert 2*3*3+(weight-3)**2//2 < need+4*3
        r = weight-support
        doubles = support-r
        if t == 5:
            assert (r, doubles) == (4, 2)
            five_shortfall()
            continue
        maxima = []
        for b in range(r+1):
            upper = min(weight**2//2, 4*(support+(r-2)*b)+doubles**2//2)
            assert upper < need+4*b
            maxima.append(upper)
        print('six blanks, singletons', p, 'ordered weight bounds by charge', maxima)


def previous(e):
    for t, p, s in triples(e):
        if s < 39 or (t >= 7 and s < 40) or (t == 7 and p > 19) or (t == 8 and p > 16):
            continue
        if margin(e, t, p, s) >= max(0, t*t-4*t) and nine(e, t, p, s):
            yield t, p, s


def census():
    rows = []
    for e in range(126, 131):
        before = set(previous(e))
        counts = [0]*6
        for t, p, s in before:
            weight, support = s+t-34, 34-t-p
            excess = weight-support
            q = max(0, weight-2*support)
            # Compare with the two formulas in terms of the degree sum.
            m = 2*e
            assert q == max(0, s+3*t+2*p-102)
            quad = q*(133-e) > 272-m-2*excess+q
            deletion = 4*excess+q*(6+4*max(0, 128-e)) > 22*m-34*162
            assert quad == (q*(264-m)+2*m+4*s+8*t+4*p > 816)
            assert deletion == (5236+4*s+8*t+4*p+q*(6+2*max(0, 256-m)) > 22*m)
            # Charge disjoint neighborhoods against deficits below eight,
            # then against the surplus of the order-34 deletion line.
            if quad:
                counts[0] += 1
            elif deletion:
                counts[1] += 1
            elif t == 5 and p > 23:
                counts[2] += 1
            elif s == 39 and t == 5 and p > 22:
                counts[3] += 1
            elif s == 39 and t == 6 and p > 19:
                counts[4] += 1
            else:
                counts[5] += 1
        assert sum(counts) == len(before)
        rows.append((len(before), *counts))
    assert [row[0] for row in rows] == [570, 482, 358, 222, 105]
    assert [row[-1] for row in rows] == [504, 434, 332, 210, 99]
    totals = tuple(map(sum, zip(*rows)))
    assert totals == (1737, 130, 6, 7, 5, 10, 1579)
    print('edges, prior, quad, deletion, five full, five at 39, six at 39, remaining')
    for e, row in enumerate(rows, 126):
        print(e, *row)
    print('total', *totals)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    local_bounds()
    five_full()
    walks()
    at_39()
    census()
