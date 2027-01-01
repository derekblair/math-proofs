"""Prescribed arrows versus full rows on a fixed binary expansion.

The five positions are the root, the fork below it, the two tips of
that fork and the empty padding tip at the root. Compare decisions
and inclusion of the accepted roots. Equality of root sets can fail.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product
from random import Random

from jump_leaf_hidden_replay import direct
from jump_width_compass_replay import oracle
from jump_width_holes_replay import adjacency, components, neighbourhood
from jump_width_profiles_replay import bits, subsets


EDGES = ((0, 1), (1, 2), (1, 3), (0, 4))
NODES = range(5)


def branch(i, j):
    reached = {j}
    for _ in NODES:
        reached.update(v for u, v in product(NODES, repeat=2)
                       if u in reached and v != i and (min(u, v), max(u, v)) in EDGES)
    return reached


SIDES = {i: {j: branch(i, j) for j in NODES if (min(i, j), max(i, j)) in EDGES}
         for i in NODES}


def marks(adj, boundary, cap, counts):
    piece = oracle(adj, cap)
    universe = sum(adj)

    @cache
    def local(i, bag, masks):
        neutral = 0
        arrows = [0]*5
        for c in components(adj, universe ^ bag):
            if not c & boundary:
                if not piece(c):
                    counts['failed pieces'] += 1
                    return None
                neutral |= c
                continue
            dirs = [j for j, side in SIDES[i].items() if any(masks[t] & c for t in side)]
            if len(dirs) != 1:
                counts['conflicting directions'] += 1
                return None
            arrows[dirs[0]] |= c
        return neutral, arrows

    def check(bags, masks):
        at = [local(i, bags[i], masks) for i in NODES]
        if None in at:
            return False
        repeated = False
        for i, j in EDGES:
            n, a = at[i]
            m, b = at[j]
            left, right = a[j], b[i]
            if left & right or left | right | (bags[i] & bags[j]) | (n & m) != universe:
                return False
            if neighbourhood(adj, left) & right:
                counts['opposing endpoints'] += 1
                return False
            repeated |= bool(n & m)
        counts['repeated neutral'] += repeated
        return True

    return check


def comparison(adj, boundary, cap, counts):
    full = sum(adj)
    fixed = direct(adj, boundary, cap, counts)
    passes = marks(adj, boundary, cap, counts)

    @cache
    def options(mask, load):
        return tuple(b for b in subsets(full, 0) if b & boundary == mask
                     and (b & ~boundary).bit_count() <= load and b.bit_count() <= cap)

    def trial(target):
        masks = tuple(m for m, _ in target) + (0,)
        choices = tuple(options(*label) for label in target)
        roots = fixed(choices, False)
        found = set()
        complete = masks[0] | masks[1] | masks[2] | masks[3] == boundary
        for assignment in product(*choices):
            counts['bag assignments'] += 1
            if complete and passes(assignment + (0,), masks):
                found.add(assignment[0])
                counts['passes'] += 1
        assert found <= roots and bool(found) == bool(roots), (adj, boundary, cap, target, roots, found)
        counts['targets'] += 1
        counts['accepted'] += bool(roots)
        counts['strict root inclusion'] += found != roots
        return roots, found

    return trial


def main():
    stats = Counter()
    single = comparison({1: 0}, 0, 1, stats)
    assert single(((0, 1), (0, 0), (0, 0), (0, 0))) == ({0, 1}, {0})
    print('one isolated name, full roots {empty, singleton}, arrow roots {empty}')
    stats = Counter()
    for n in range(4):
        edges = list(combinations(range(n), 2))
        for code in range(1 << len(edges)):
            adj = adjacency(n, [e for j, e in enumerate(edges) if code >> j & 1])
            for boundary in (range(2) if n else (0,)):
                for cap in (1, 2):
                    trial = comparison(adj, boundary, cap, stats)
                    labels = [(m, i) for m in subsets(boundary, 0)
                              for i in range(cap-m.bit_count()+1)]
                    for target in product(labels, repeat=4):
                        trial(target)
    print('through three, empty or first name on boundary', dict(sorted(stats.items())))
    rng = Random(196104)
    stats = Counter()
    for _ in range(160):
        adj = adjacency(5, [e for e in combinations(range(5), 2) if rng.randrange(3) == 0])
        trial = comparison(adj, 3, 3, stats)
        for _ in range(50):
            masks = [rng.randrange(4) for _ in range(4)]
            trial(tuple((m, rng.randrange(4-m.bit_count())) for m in masks))
    assert stats['repeated neutral'] and stats['conflicting directions'] and stats['strict root inclusion']
    print('five names, first two on boundary', dict(sorted(stats.items())))


if __name__ == '__main__':
    main()
