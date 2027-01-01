"""Compare complete leaf catalogues with elimination after root completion.

Every subset is proposed as an exact root bag. Making its vertices a
clique forces a common bag in any decomposition. A copy of the subset
can then be attached as a new root. This oracle uses no boundary or
profile, and tries all elimination orders on the completed graph.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product

from jump_leaf_segment_replay import tables
from jump_width_bulk_replay import words
from jump_width_completion_replay import exact_width
from jump_width_holes_replay import adjacency
from jump_width_profiles_replay import subsets


# None is padding, (mask,) a tip, (mask, left, right) a group at a fork.
@cache
def names(q):
    if q is None:
        return 0
    if len(q) == 1:
        return q[0]
    return q[0] | names(q[1]) | names(q[2])


def groups(q):
    return 0 if q is None else 1 + sum(groups(child) for child in q[1:])


@cache
def shapes(boundary):
    masks = list(subsets(boundary, 0))

    def branch(c, total, q):
        live = names(q)
        return (live & ~c and not live & c & ~q[0]
                and (live != total or q[0] != c))

    def forks(left, right):
        for c, l, r in product(masks, left, right):
            total = c | names(l) | names(r)
            if (branch(c, total, l) and (r is None or branch(c, total, r))
                    and not names(l) & names(r) & ~c):
                yield c, l, r

    # Fuel always dominates the budget. Both children use smaller budgets.
    a = boundary.bit_count()
    budget = max(1, a)*(2*a+1)
    layer = [{None}]
    for d in range(1, budget+1):
        current = {None} | {(c,) for c in masks}
        for i in range(d):
            current.update(forks(layer[i], layer[d-1-i]))
        assert all(groups(q) <= d for q in current)
        layer.append(current)
    pool = layer[-1]
    # Check closure also when both child budgets are unrestricted.
    assert set(forks(pool, pool)) <= pool
    return [q for q in pool if q is not None and names(q) == boundary]


def catalogue(adj, boundary, cap, stats):
    tip, segment = tables(adj, boundary, cap)
    vertices = sum(adj)

    @cache
    def offers(q):
        # Count assignments together only if their entire row sets agree.
        # No root projection or dominance pruning inside the recursion.
        if q is None:
            return Counter({tip(0, 0): 1})
        mask = q[0]
        room = cap-mask.bit_count()
        if room < 0:
            return Counter()
        if len(q) == 1:
            return Counter(tip(mask, i) for i in range(room+1))
        result = Counter()
        for left, i in offers(q[1]).items():
            for right, j in offers(q[2]).items():
                for w in words(room):
                    result[segment(mask, w, left, right)] += i*j
        return result

    roots = set()
    for q in shapes(boundary):
        for rows, count in offers(q).items():
            found = {b for b, seen in rows if seen == vertices}
            assert all(b & boundary == q[0] for b in found)
            stats['assignments'] += count
            if found:
                stats['passing assignments'] += count
                roots.update(found)
    return roots


def main():
    stats = Counter()
    for size in range(3):
        candidates = shapes((1 << size)-1)
        print('boundary', size, 'shapes', len(candidates), 'most groups', max(map(groups, candidates)))
    for n in range(5):
        vertices = (1 << n)-1
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            edges = {e for i, e in enumerate(pairs) if code >> i & 1}
            adj = adjacency(n, edges)
            stats['graphs'] += 1
            widths = {}
            for b in subsets(vertices, 0):
                root = [i for i in range(n) if b >> i & 1]
                widths[b] = exact_width(n, edges | set(combinations(root, 2)))
            for cap in range(1, 4):
                expected = {b for b, width in widths.items() if width < cap}
                assert bool(expected) == (widths[0] < cap)
                for boundary in subsets(vertices, 0):
                    if boundary.bit_count() > 2:
                        continue
                    actual = catalogue(adj, boundary, cap, stats)
                    assert actual == expected, (edges, boundary, cap, actual, expected)
                    stats['catalogues'] += 1
                    stats['empty catalogues'] += int(not actual)
                    stats['root checks'] += len(widths)
                    stats['feasible roots'] += len(actual)
                    if actual:
                        stats['rejections from fill'] += sum(
                            b.bit_count() <= cap and b not in actual for b in widths)
    assert stats['empty catalogues'] and stats['rejections from fill']
    assert 0 < stats['passing assignments'] < stats['assignments']
    print('through four vertices', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
