"""Test induced row distances against the possible joins at the first large fork.

The two children have at most k marked vertices each. Allow arbitrary internal
edges. A future join required by a crossing edge must fill the whole rectangle
between the two colours without creating a nonedge. This relaxation tests a
necessary condition for a presentation, even without constructing its children.
"""

from collections import Counter
from itertools import combinations, product


def rows(n, edges):
    result = [0]*n
    for x, y in edges:
        result[x] |= 1 << y
        result[y] |= 1 << x
    return result


def distance(graph, marked):
    mask = sum(1 << i for i in marked)
    return min((((graph[x] ^ graph[y]) & mask).bit_count()
                for x, y in combinations(marked, 2)), default=0)


def joins(graph, left, right, colours):
    # Include the diagonal among forbidden pairs. Crossing edges start absent.
    need = {(colours[x], colours[y]) for x in left for y in right
            if graph[x] >> y & 1}
    need |= {(b, a) for a, b in need}
    return all((colours[x], colours[y]) not in need or graph[x] >> y & 1
               for x in colours for y in colours)


def small():
    """All labelled triangle-free graphs, all marks and every first fork at k=3."""
    counts = Counter()
    for n, expected in enumerate((1, 1, 2, 7, 41, 388, 5789)):
        pairs = list(combinations(range(n), 2))
        # The graph enumeration includes every labelling. Fix the first child
        # to be the smaller initial segment and quotient out colour names.
        cuts = [(range(i), range(i, n)) for i in range(n-3, n//2+1)] if n > 3 else []
        assignments = []
        for word in product(range(3), repeat=n) if cuts else ():
            if tuple(dict.fromkeys(word)) != tuple(range(len(set(word)))):
                continue
            equal = [(x, y) for x, y in pairs if word[x] == word[y]]
            assignments.append((dict(enumerate(word)), equal))
        total = 0
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
            graph = rows(n, edges)
            if any(graph[x] & graph[y] for x, y in edges):
                continue
            total += 1
            neighbours = [{y for y in range(n) if graph[x] >> y & 1} for x in range(n)]
            for mark in range(1 << n):
                marked = {i for i in range(n) if mark >> i & 1}
                reference = min((len((neighbours[x] ^ neighbours[y]) & marked)
                                 for x, y in combinations(marked, 2)), default=0)
                assert distance(graph, marked) == reference
                assert not (len(marked) > 3 and reference >= 4)
                counts['marked sets'] += 1
            for left, right in cuts:
                for colours, equal in assignments:
                    counts['fork tests'] += 1
                    if joins(graph, left, right, colours):
                        # Same-colour rows must agree on every exterior column,
                        # including any other marks beyond this fork.
                        counts['join compatible'] += 1
                        assert any((graph[x] ^ graph[y]).bit_count() < 4 for x, y in equal)
        assert total == expected
        counts['graphs'] += total
    assert counts['fork tests'] > counts['join compatible'] > 0
    return counts


def fano():
    """Point-line incidence with two extra maximal neighbours of point zero."""
    edges = {(x, j+7) for j in range(7) for x in (j, (j+1) % 7, (j+3) % 7)}
    edges.update({(0, 14), (0, 15)})
    assert len(edges) == 23 and all(x < 7 <= y for x, y in edges)
    graph = rows(16, edges)
    core = tuple(range(14))
    assert distance(graph, range(16)) == 0
    inside = [row & ((1 << 14)-1) for row in graph[:14]]
    assert all(row.bit_count() == 3 for row in inside)
    assert max((a & b).bit_count() for a, b in combinations(inside, 2)) == 1
    assert distance(graph, core) == 4
    hits = Counter()
    for n in range(4, 17):
        for marked in combinations(range(16), n):
            if distance(graph, marked) >= 4:
                hits[n] += 1
    assert hits[14]
    return inside, hits


def reject_forks(graph, k):
    """Drop all unmarked leaves and inspect all possible first large supports."""
    counts = Counter()
    for size in range(k+1, 2*k+1):
        for support in combinations(range(len(graph)), size):
            counts['supports'] += 1
            mask = sum(1 << i for i in support)
            labels = {x: graph[x] & ~mask for x in support}
            distinct = len(set(labels.values()))
            if distinct > k:
                counts['too many exterior rows'] += 1
                continue
            # In the surviving cases all k colours are forced, up to permutation.
            assert distinct == k
            for n in range(size-k, k+1):
                for left in combinations(support, n):
                    if support[0] not in left:
                        continue
                    right = set(support) - set(left)
                    assert not joins(graph, left, right, labels)
                    counts['failed joins'] += 1
    return counts


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('through six vertices', dict(small()))
    incidence, counts = fano()
    print('marked sets by size at distance at least four', dict(counts))
    for palette in (3, 4):
        print('Fano incidence, rejected palette', palette, dict(reject_forks(incidence, palette)))
