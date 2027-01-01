"""Fixed expansions, ternary row bound and the two forget counters.

Compare the retained-tree dynamic program against direct bag assignments.
The direct check uses vertex introductions and covered edge sets. It does
not use the child separation tests of the table. Empty side tips allow
unary chains to use the same binary representation.
"""

from collections import Counter
from itertools import combinations, product
from random import Random

from jump_width_holes_replay import adjacency
from jump_width_profiles_replay import bits, subsets


def trial(adj, z, boundary, width, parents, masks, loads, stats):
    choices = [[b for b in subsets(z, 0) if b & boundary == mask
                and (b & ~boundary).bit_count() <= load and b.bit_count() <= width+1]
               for mask, load in zip(masks, loads)]
    rows = []
    for i, options in enumerate(choices):
        children = [j for j in range(i) if parents[j] == i]
        assert len(children) in (0, 2)
        result = set()
        for b in options:
            for pair in product(*(rows[j] for j in children)):
                if any(b & seen & ~child or any(adj[x] & z & ~seen for x in bits(seen & ~b))
                       for child, seen in pair):
                    continue
                if pair and pair[0][1] & pair[1][1] & ~b:
                    continue
                result.add((b, b | pair[0][1] | pair[1][1] if pair else b))
        assert len(result) <= 3**z.bit_count()
        rows.append(result)
        stats['tables'] += 1
        stats['states'] += len(result)
    expected = set()
    for bags in product(*choices):
        stats['assignments'] += 1
        forgotten = [b if p is None else b & ~bags[p] for b, p in zip(bags, parents)]
        if sum(b.bit_count() for b in forgotten) != z.bit_count():
            continue
        if any(sum(bool(d & x) for d in forgotten) != 1 for x in bits(z)):
            continue
        # Each vertex occurs in exactly one connected interval of the tree.
        if any(not any((b & (x | y)) == (x | y) for b in bags)
               for x, y in combinations(bits(z), 2) if adj[x] & y):
            continue
        expected.add((bags[-1], z))
        stats['witnesses'] += 1
        if stats['witnesses'] % 19 == 1:
            for cut in subsets(z, 0):
                total = sum((d & cut).bit_count() for d in forgotten)
                assert total == cut.bit_count()
                for c in subsets(z, 0):
                    outside = sum((d & cut & ~c).bit_count() for d in forgotten)
                    assert outside == (cut & ~c).bit_count() <= total
                    stats['counter pairs'] += 1
    assert {r for r in rows[-1] if r[1] == z} == expected
    stats['accepted' if expected else 'rejected'] += 1


def main():
    stats = Counter()
    for n in range(4):
        edges = list(combinations(range(n), 2))
        for code in range(1 << len(edges)):
            adj = adjacency(n, [e for i, e in enumerate(edges) if code >> i & 1])
            z = sum(adj)
            boundary = 1 if n else 0
            for masks in product(list(subsets(boundary, 0)), repeat=3):
                for loads in product(range(max(n, 1)), repeat=3):
                    trial(adj, z, boundary, 1, (2, 2, None), masks, loads, stats)
    print('three positions', dict(sorted(stats.items())))
    rng = Random(1969903)
    stats = Counter()
    for _ in range(1200):
        adj = adjacency(5, [e for e in combinations(range(5), 2) if rng.randrange(3) == 0])
        z = rng.randrange(32)
        boundary = rng.randrange(32) & z
        if (z & ~boundary).bit_count() > 3:
            boundary |= (z & ~boundary) & -(z & ~boundary)
        masks = [rng.randrange(32) & boundary for _ in range(5)]
        loads = [rng.randrange(3) for _ in range(5)]
        trial(adj, z, boundary, rng.randrange(3), (2, 2, 4, 4, None), masks, loads, stats)
    assert stats['counter pairs'] and stats['accepted'] and stats['rejected']
    print('five positions with induced graphs', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
