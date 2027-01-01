"""Join two independently tested leaves at their common boundary.

For each tested shape retain a minimal family of feasible load targets.
The reference computation uses elimination permutations on the whole
graph. Each leaf has its own private vertices and no edges cross between
the private parts.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product

from jump_width_bulk_replay import fits, sequential, words
from jump_width_compass_replay import solver
from jump_width_completion_replay import exact_width
from jump_width_profiles_replay import bits, combine


def frontier(tree, cap, private_count, test):
    """Search the product of typical word lists, pruning by dominance."""
    groups = []

    def visit(node):
        mask, _, kids = node
        # Actual loads never exceed the number of private names.
        room = min(private_count, cap-mask.bit_count())
        options = words(room) if kids else [(x,) for x in range(room+1)]
        groups.append((options, (room,)))
        for child in kids:
            visit(child)

    visit(tree)
    kept = []

    def read(node, loads):
        mask, _, kids = node
        return mask, next(loads), tuple(read(c, loads) for c in kids)

    def search(prefix):
        i = len(prefix)
        low = read(tree, iter(prefix + [(0,)] * (len(groups)-i)))
        if any(fits(row, low) for row in kept):
            return
        if test(low):
            kept[:] = [row for row in kept if not fits(low, row)]
            kept.append(low)
            return
        if i == len(groups):
            return
        # Failure with all remaining words at maximum excludes this box.
        high = read(tree, iter(prefix + [top for _, top in groups[i:]]))
        if test(high):
            for word in groups[i][0]:
                search(prefix + [word])

    search([])
    return kept


def replay(size, count, stats):
    """All labelled graphs for this fixed split. Cache relabelled leaf tables."""
    boundary = (1 << size)-1
    private = tuple(range(size, size+count))
    internal = list(combinations(range(size), 2))
    others = list(combinations(private, 2)) + list(product(range(size), private))
    n = size+2*count

    @cache
    def shapes(common, cap):
        # Exercise fork shapes on the smaller instances. On the six-vertex
        # ones this is still the final join, so root a full decomposition at
        # boundary vertex 0 before projecting onto the two leaves.
        return sorted(t for t in sequential(boundary, common, cap) if n < 6 or t[0] & 1)

    @cache
    def leaf(common, local, cap):
        edges = common | frozenset((1 << u, 1 << v) for u, v in local)
        adj = {b: 0 for b in bits((1 << (size+count))-1)}
        for x, y in edges:
            adj[x] |= y
            adj[y] |= x
        tested = solver(adj, boundary, cap, stats)

        @cache
        def test(row):
            stats['target tests'] += 1
            return tested(row)

        table = {}
        for tree in shapes(common, cap):
            rows = frontier(tree, cap, count, test)
            if rows:
                table[tree] = rows
                stats['retained rows'] += len(rows)
        stats['leaf tables'] += 1
        return table

    def joint(left, right, cap):
        # The leaf labels in each profile refer only to the common boundary.
        for tree in left.keys() & right.keys():
            for a, b in product(left[tree], right[tree]):
                if next(combine(a, b, cap), None) is not None:
                    return True
        return False

    def subsets(pairs):
        return [frozenset(e for i, e in enumerate(pairs) if code >> i & 1)
                for code in range(1 << len(pairs))]

    def shift(v):
        return v+count if v >= size else v

    local = subsets(others)
    for inside in subsets(internal):
        common = frozenset((1 << u, 1 << v) for u, v in inside)
        for first, second in product(local, repeat=2):
            edges = inside | first | {(shift(x), shift(y)) for x, y in second}
            expected = exact_width(n, edges)
            stats['graphs'] += 1
            for k in range(size+count):
                left = leaf(common, first, k+1)
                right = leaf(common, second, k+1)
                answer = joint(left, right, k+1)
                assert answer == (expected <= k), (edges, k, expected)
                stats['budgets'] += 1
                stats['accepted' if answer else 'rejected'] += 1
                if left and right and not answer:
                    stats['failed joins of feasible leaves'] += 1
                    if size == 2 and not inside and first == second:
                        if first == {(0, 2), (1, 2)} and k == 1:
                            stats['four-cycle'] += 1
                        if first == frozenset(others) and count == 2 and k == 2:
                            stats['two diamonds'] += 1


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    for size, count in ((1, 2), (2, 1), (2, 2)):
        stats = Counter()
        replay(size, count, stats)
        if size == 1:
            assert not stats['failed joins of feasible leaves']
        else:
            assert stats['four-cycle'] == 1
            if count == 2:
                assert stats['two diamonds'] == 1
        print('boundary', size, 'private per side', count, dict(sorted(stats.items())))


if __name__ == '__main__':
    main()
