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


def forks(n, graphs, counts):
    """Check all palettes with 1 <= k < n. Run one bit per labelled graph."""
    pairs = list(combinations(range(n), 2))
    all_graphs = (1 << len(graphs))-1
    edges = {(x, y): sum(1 << i for i, g in enumerate(graphs) if g[x] >> y & 1)
             for x, y in pairs}
    far = {(x, y, k): sum(1 << i for i, g in enumerate(graphs)
                         if (g[x] ^ g[y]).bit_count() > k)
           for x, y in pairs for k in range(1, n)}
    # Every labelling occurs, so take the smaller child to be an initial
    # segment and number colours in order of first use.
    for word in product(range(n-1), repeat=n):
        if tuple(dict.fromkeys(word)) != tuple(range(len(set(word)))):
            continue
        full, equal = {}, []
        for x, y in pairs:
            a, b = key = tuple(sorted((word[x], word[y])))
            if a == b:
                full[key] = 0  # No join of a colour to itself.
                equal.append((x, y))
            else:
                full[key] = full.get(key, all_graphs) & edges[x, y]
        for cut in range(1, n//2+1):
            ok = all_graphs
            for x in range(cut):
                for y in range(cut, n):
                    # A crossing edge forces the complete rectangle.
                    key = tuple(sorted((word[x], word[y])))
                    ok &= ~edges[x, y] | full[key]
            for k in range(max(n-cut, len(set(word))), n):
                counts[k]['fork tests'] += len(graphs)
                counts[k]['join compatible'] += ok.bit_count()
                # Equal colours agree on every exterior column. If all such
                # pairs differ in > k columns here, the fork must fail.
                bad = ok
                for x, y in equal:
                    bad &= far[x, y, k]
                assert not bad


def small():
    """All labelled triangle-free graphs and all marks through six vertices."""
    counts = Counter()
    checks = {k: Counter() for k in range(1, 6)}
    for n, expected in enumerate((1, 1, 2, 7, 41, 388, 5789)):
        pairs = list(combinations(range(n), 2))
        graphs = []
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
            graph = rows(n, edges)
            if any(graph[x] & graph[y] for x, y in edges):
                continue
            graphs.append(graph)
            neighbours = [{y for y in range(n) if graph[x] >> y & 1} for x in range(n)]
            for mark in range(1 << n):
                marked = {i for i in range(n) if mark >> i & 1}
                reference = min((len((neighbours[x] ^ neighbours[y]) & marked)
                                 for x, y in combinations(marked, 2)), default=0)
                assert distance(graph, marked) == reference
                assert not (len(marked) > 3 and reference >= 4)
                counts['marked sets'] += 1
        assert len(graphs) == expected
        counts['graphs'] += len(graphs)
        if n >= 2:
            forks(n, graphs, checks)
    # Compare the k=3 column with the scalar complete-join enumeration.
    assert checks[3] == {'fork tests': 723314, 'join compatible': 10596}
    return counts, checks


def projective_plane():
    """PG(2,3). Check the certificate alone, without a search over supports."""
    vectors = [v for v in product(range(3), repeat=3) if next((x for x in v if x), 0) == 1]
    assert len(vectors) == 13
    edges = {(i, j+13) for i, point in enumerate(vectors) for j, line in enumerate(vectors)
             if sum(a*b for a, b in zip(point, line)) % 3 == 0}
    assert len(edges) == 52 and all(x < 13 <= y for x, y in edges)
    graph = rows(26, edges)
    assert all(row.bit_count() == 4 for row in graph)
    assert max((a & b).bit_count() for a, b in combinations(graph, 2)) == 1
    distances = Counter((a ^ b).bit_count() for a, b in combinations(graph, 2))
    assert distances == {6: 156, 8: 169}
    assert distance(graph, range(26)) == 6 > 5
    return distances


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
    totals, columns = small()
    print('through six vertices', dict(totals))
    for palette, tests in columns.items():
        print('through six vertices, palette', palette, dict(tests))
    incidence, counts = fano()
    print('marked sets by size at distance at least four', dict(counts))
    for palette in (3, 4):
        print('Fano incidence, rejected palette', palette, dict(reject_forks(incidence, palette)))
    print('PG(2,3) incidence, pair counts by distance', dict(projective_plane()))
