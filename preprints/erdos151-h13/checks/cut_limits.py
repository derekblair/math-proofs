"""Check incidences at excess seven and replay the long-row census.

Use the 83-edge deletion bound independently of the Lean files.
At a tight triple, two other pairwise nonadjacent vertices cannot
retain at most four and at most five neighbors, respectively.
"""
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from missed_leaves import current as before
from triple_partitions import external_pass


def payments(total, minimum):
    # Order the vertices of positive spare, putting doubles first.
    # Extra vertices of positive spare are allowed.
    for n in range(minimum, total+1):
        for weights in product(range(1, total+1), repeat=n):
            if sum(weights) == total:
                yield weights


def amount(weights, mask):
    return sum(w for i, w in enumerate(weights) if mask >> i & 1)


def leaves(weights, need):
    # The leaves have a common center and at most two common
    # neighbors overall. Intersect their sets of paying neighbors.
    masks = [m for m in range(1 << len(weights)) if amount(weights, m) >= need]
    for y, z in product(masks, repeat=2):
        if (y & z).bit_count() <= 1:
            yield y, z


def forks(e):
    need = 129-e
    tried = covered = same = 0
    for weights in payments(2*need, 2):
        full = (1 << len(weights))-1
        # Each isolated edge divides the spare equally. A mask
        # specifies the payers adjacent to its first end.
        halves = [m for m in range(full+1) if amount(weights, m) == need]
        for (y, z), a, b in product(leaves(weights, need), halves, halves):
            tried += 1
            ends = (a, full ^ a, b, full ^ b)
            # At equality in the leaf demand the deletion leaves
            # e-48+2+need = 83 edges. A shared payer would force
            # the other leaf down to four and an end down to five.
            if y & z and min(amount(weights, y), amount(weights, z)) == need:
                assert any(y & z & r for r in ends)
                continue
            assert y | z == full
            covered += 1
            # The first two payers are doubles. Their pairs both
            # fit in the three center marks, so they cannot meet
            # opposite ends of the same edge.
            if any((r & 3).bit_count() == 1 for r in ends):
                continue
            same += 1
            u, v = [r for r in ends if r & 1]
            # Delete at u. The other end chosen by both doubles is
            # on the other edge. It retains at most four neighbors,
            # while a leaf sharing the first double retains at most five.
            assert e-48+2+amount(weights, u) == 83
            other = 6-(u & v).bit_count()
            leaf = 6-max((y & u).bit_count(), (z & u).bit_count())
            assert other <= 4 and leaf <= 5
    assert (tried, covered, same) == {127: (2156, 272, 40), 128: (32, 8, 0)}[e]
    print('fork', e, 'endpoint and leaf choices', tried, 'after leaf cuts', covered,
          'excluded at isolated ends', same)


def squares():
    # After the first square only one spare unit is available to
    # the four other triples. Try every graph on them and every
    # neighborhood of its payer, including an empty neighborhood.
    pairs = list(combinations(range(4), 2))
    for bits in range(1 << len(pairs)):
        rows = [0]*4
        for k, (i, j) in enumerate(pairs):
            if bits >> k & 1:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
        if any(rows[i] & rows[j] and rows[i] >> j & 1 for i, j in pairs):
            continue
        for mask in range(16):
            if any(row & mask and mask >> i & 1 for i, row in enumerate(rows)):
                continue
            cuts = [127-48+2*row.bit_count()+((mask >> i) & 1)
                    for i, row in enumerate(rows)]
            if min(cuts) < 83:
                continue
            assert all(row.bit_count() == 2 for row in rows)
            if any((rows[i] & rows[j]).bit_count() + ((mask >> i) & (mask >> j) & 1) > 2
                   for i, j in pairs):
                continue
            # The two opposite vertices already have two common
            # neighbors. Thus any exterior point hits at most one
            # vertex per square. At a tight vertex it cannot also
            # hit the other square by the degree-four cut bound.
            assert cuts.count(83) >= 3
            assert (4+cuts.count(83))*(6-2) > 34-8
            yield cuts.count(83)


def missed_double():
    # x pays one of four units. All other payers are adjacent
    # to x. A sole payer of three would share both leaves with
    # the center, impossible at degrees five and six.
    tried = forced = 0
    for weights in payments(3, 1):
        for y, z in leaves(weights, 2):
            if amount(weights, y & z) == 3:
                assert 8-3+6 < 10+2
                continue
            tried += 1
            assert y & z
            if amount(weights, y) > amount(weights, z):
                y, z = z, y
            assert amount(weights, y) == 2
            # Delete at y. The center and common payer are lost
            # at z. The degree-seven x must retain at least six.
            if 7-y.bit_count() < 6:
                continue
            assert y == y & z and amount(weights, y & z) == 2
            forced += 1
            # The common payer now has degree six. A triple in
            # another block adjacent to it would retain at most
            # five in the same cut, again impossible.
            assert 8-amount(weights, y & z) == 6
    assert (tried, forced) == (12, 6)
    counts = list(squares())
    assert sorted(counts) == [3]*12+[4]*3
    print('missed double, leaf choices', tried, 'forcing first square', forced,
          'second squares by tight count', [(i, counts.count(i)) for i in (3, 4)])


def paths(weights):
    # The missed triple x has all four spare units on its neighbors.
    # A leaf must have a paying neighbor, hence lose a neighbor on
    # deleting x. Its sibling also loses one. Neither can lose two.
    for y, z in leaves(weights, 2):
        if max(y.bit_count(), z.bit_count()) > 1:
            continue
        # At a leaf receiving exactly two units, the other leaf
        # cannot lose both its center and the same payer. Otherwise
        # x would retain at most five in the leaf cut.
        if y & z:
            if amount(weights, y) > 2:
                # The center and payer have both leaves in common.
                assert (8-amount(weights, y))+6 < 10+2
            continue
        yield y, z


def missed_triple():
    # With at least three doubles a block on three vertices is
    # available by the two-center argument. Even one path fails.
    tried = 0
    for weights in payments(4, 3):
        tried += sum(1 for _ in leaves(weights, 2))
        assert not list(paths(weights))
    assert tried == 99
    print('missed triple, at least three doubles, leaf choices excluded', tried)

    # All doubles meet x. Two occupied partitions would cover
    # every label, contrary to the seven-triple cover bound.
    # If y lost two neighbors on deleting x, a block outside
    # both would see no spare. Its internal minimum degree
    # would be two. Try all such bipartite blocks of order <= 5.
    blocks = []
    for a, b in ((2, 2), (2, 3), (3, 2)):
        for bits in range(1 << (a*b)):
            left = [(bits >> (i*b)) & ((1 << b)-1) for i in range(a)]
            right = [sum(((r >> j) & 1) << i for i, r in enumerate(left)) for j in range(b)]
            if min(r.bit_count() for r in left+right) < 2:
                continue
            if all((u & v).bit_count() <= 2 for side in (left, right)
                   for u, v in combinations(side, 2)):
                blocks.append((a, b, bits))
    assert blocks == [(2, 2, 15)]
    # Every vertex of this square leaves 83 edges. The other three
    # triples have closed neighborhoods of size seven, intersecting
    # pairwise in at most two vertices. The whole union is disjoint
    # from the square and all its exterior neighbors.
    assert min(3*7-sum(overlaps) for overlaps in product(range(3), repeat=3)) + 4*5 > 34

    # Thus every triple other than x sees at most one payer.
    # An isolated triple would need four spare units. On an isolated
    # edge both doubles must meet the same end because their pairs
    # are in the three marks opposite x and must intersect.
    choices = 0
    for weights in payments(4, 2):
        assert max(weights) < 4
        full = (1 << len(weights))-1
        for a in range(full+1):
            if amount(weights, a) == 2 and (a & 3) in (0, 3):
                assert max(a.bit_count(), (full ^ a).bit_count()) >= 2
        # The two other blocks are therefore paths of order three.
        # Both doubles fit both center labels. Thus they repeat
        # the same pair P. The four leaves and x avoid P.
        for (y, z), (u, v) in product(paths(weights), repeat=2):
            choices += 1
            assert weights == (2, 2) and (y | z) == (u | v) == 3
            pair = 2*(3+2)-2*2
            rest = 4*(3+4)-5*3
            assert (pair, rest, pair+rest) == (6, 13, 19)
    assert choices == 4
    # The two rows on P have length at most seven and share two
    # centers and two doubles. Ten vertices are required in their
    # union by restoration. Each double adds one to the charge.
    for r, s, common in product(range(8), range(8), range(4, 8)):
        if r+s-common >= 10:
            assert (r, s, common) == (7, 7, 4)
    charge = 186-18+2*(10*9+2)
    # Seven triples and two doubles give 25 non-private marks.
    lower = (charge-2*127-2*4)//2
    assert charge == 352 and lower == 45 and 25+pair+rest == 44
    print('missed triple, two doubles, path choices', choices,
          'incidence lower bound', lower, 'upper bound', 25+pair+rest)


def current(e):
    for t, p, s in before(e):
        if s+2*t+p == 75:
            doubles = 27-t-p
            if e >= 128 and doubles >= 2:
                continue
            if e == 127 and s >= 40 and doubles >= 2:
                continue
        yield t, p, s


def census():
    lost = {127: {(3, 22, 47), (4, 21, 46), (5, 20, 45), (6, 19, 44), (7, 18, 43),
                  (4, 20, 47), (5, 19, 46), (6, 18, 45), (7, 17, 44)},
            128: {(3, 22, 47), (4, 21, 46), (5, 20, 45), (6, 19, 44)}}
    source, external = [], []
    for e in range(126, 131):
        old, new = set(before(e)), set(current(e))
        assert new <= old and old-new == lost.get(e, set())
        assert all(map(external_pass, old-new))
        source.append(len(new))
        external.append(sum(map(external_pass, new)))
    assert source == [398, 377, 300, 197, 91] and sum(source) == 1363
    assert external == [397, 375, 298, 196, 91] and sum(external) == 1357
    print('source', source, sum(source), 'external', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    forks(127)
    forks(128)
    missed_double()
    missed_triple()
    census()
