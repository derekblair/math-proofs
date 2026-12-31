"""The selected cuts as a disjoint union of small cuts and charged cuts.

Beyond size ``3b`` a selected cut keeps at most ``b`` names outside one
block. Two disjoint blocks cannot both have this property. So the
weighted census of the selected cuts is the census of the small cuts
plus one census per block.

Part one checks the identity for every family of pairwise disjoint
blocks on up to six names, every budget through two, all candidate
sets and random subfamilies with random weights. A control with two
overlapping blocks shows that the separate counts then double count.

Part two builds layouts on all labelled graphs through five vertices by
recursive bisection with covers, and checks the weighted census of the
genuine minimal separators of every budget against the two counts.
"""

from collections import Counter
from itertools import combinations
from random import Random

from jump_width_detour_replay import shores
from jump_width_holes_replay import adjacency, components, neighbourhood
from jump_width_profiles_replay import bits, subsets
from jump_width_inherit_replay import small


def near(blocks, b, s):
    return s.bit_count() <= 3*b or any((s & ~c).bit_count() <= b for c in blocks)


def charged(blocks, b, c, s):
    return 3*b < s.bit_count() and (s & ~c).bit_count() <= b


def census(family, pick, weight):
    return sum(weight(s) for s in family if pick(s))


def partitions(mask):
    """Every family of pairwise disjoint nonempty blocks inside mask."""
    if not mask:
        yield ()
        return
    v = mask & -mask
    others = mask ^ v
    # Either v is in no block, or its block is v with any subset of the others.
    yield from partitions(others)
    for extra in subsets(others, 0):
        for rest in partitions(others ^ extra):
            yield (v | extra,) + rest


def identities(blocks, b, family, weight):
    total = census(family, lambda s: near(blocks, b, s), weight)
    low = census(family, lambda s: s.bit_count() <= 3*b, weight)
    high = sum(census(family, lambda s, c=c: charged(blocks, b, c, s), weight)
               for c in blocks)
    assert total == low + high
    count = sum(1 for s in family if near(blocks, b, s))
    assert count == (sum(1 for s in family if s.bit_count() <= 3*b)
                     + sum(1 for c in blocks for s in family if charged(blocks, b, c, s)))
    for s in family:
        if 3*b < s.bit_count():
            assert sum(1 for c in blocks if charged(blocks, b, c, s)) <= 1


def exhaustive(stats, rng):
    for n in range(7):
        names = (1 << n) - 1
        every = list(subsets(names, 0))
        table = {s: rng.randrange(1, 1000) for s in every}
        weight = table.__getitem__
        for blocks in partitions(names):
            stats['block families'] += 1
            for b in range(3):
                stats['budgets'] += 1
                identities(blocks, b, every, weight)
                for _ in range(3):
                    part = [s for s in every if rng.random() < 0.4]
                    identities(blocks, b, part, weight)
                stats['sets'] += len(every)
    # Control: overlapping blocks can charge one cut twice.
    blocks = (0b111, 0b1110)
    s = 0b1111
    assert charged(blocks, 1, blocks[0], s) and charged(blocks, 1, blocks[1], s)
    total = census([s], lambda t: near(blocks, 1, t), lambda t: 1)
    split = census([s], lambda t: t.bit_count() <= 3, lambda t: 1) + sum(
        census([s], lambda t, c=c: charged(blocks, 1, c, t), lambda t: 1)
        for c in blocks)
    assert total == 1 and split == 2
    stats['overlapping control'] += 1
    print('disjoint blocks through six names', dict(sorted(stats.items())))


def covering(adj, left, right, b):
    """Is there a set of at most b names covering all edges between the parts?"""
    crossing = [(u, v) for u in bits(left) for v in bits(adj[u] & right)]
    names = sorted(bits(left | right))
    for size in range(min(b, len(names)) + 1):
        for x in map(set, combinations(names, size)):
            if all(u in x or v in x for u, v in crossing):
                return True
    assert crossing
    return False


def layout(adj, region, b, p, stats):
    """Bisect with a cover of at most b names, as balanced as possible."""
    if region.bit_count() <= p:
        return [region]
    names = sorted(bits(region))
    best = None
    for size in range(1, len(names)):
        for members in combinations(names[1:], size - 1):
            left = names[0] | sum(members)
            right = region ^ left
            assert right and left | right == region
            if covering(adj, left, right, b):
                gap = abs(left.bit_count() - right.bit_count())
                if best is None or gap < best[0]:
                    best = (gap, left, right)
    if best is None:
        return None
    stats['forks'] += 1
    stats['covers of size ' + str(b)] += 1
    one = layout(adj, best[1], b, p, stats)
    two = layout(adj, best[2], b, p, stats)
    return None if one is None or two is None else one + two


def full_sides(adj, cut):
    return sum(1 for shore in shores(adj, sum(adj), cut) if shore == cut)


def graphs(stats):
    for n in range(6):
        pairs = tuple(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            edges = [pair for i, pair in enumerate(pairs) if code >> i & 1]
            adj = adjacency(n, edges)
            stats['graphs'] += 1
            for b in range(3):
                for p in range(1, 4):
                    blocks = layout(adj, sum(adj), b, p, stats)
                    if blocks is None:
                        stats['no layout'] += 1
                        continue
                    stats['layouts'] += 1
                    assert all(not c & d for c, d in combinations(blocks, 2))
                    assert sum(blocks) == sum(adj)
                    for k in range(n + 1):
                        cuts = [s for s in small(sum(adj), k) if shores(adj, sum(adj), s).count(s) >= 2]
                        weight = lambda s: full_sides(adj, s) * (full_sides(adj, s) - 1)
                        identities(tuple(blocks), b, cuts, weight)
                        stats['cuts'] += len(cuts)
                        stats['charged cuts'] += sum(
                            1 for s in cuts for c in blocks if charged(blocks, b, c, s))
                        stats['budget decisions'] += 1
    assert stats['charged cuts'] and stats['no layout'] and stats['layouts']
    print('labelled graphs through five', dict(sorted(stats.items())))


def main():
    rng = Random(1994)
    exhaustive(Counter(), rng)
    graphs(Counter())


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
