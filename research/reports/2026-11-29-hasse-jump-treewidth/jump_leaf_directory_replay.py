"""Compare the layered component directory with unrestricted row closure.

Check every pair of subsets, including missing root names and partially
represented components. At every depth check the smaller guarantee on
the number of names outside the root. Test a proper induced universe
with edges going outside it as well as every small labelled graph.
"""

from collections import Counter
from itertools import combinations, product

from jump_leaf_guide_replay import allows, hidden
from jump_width_holes_replay import adjacency, components
from jump_width_profiles_replay import subsets


def check(adj, vertices, edges, cap, stats):
    masks = list(subsets(vertices, 0))
    bags = [b for b in masks if b.bit_count() <= cap]
    parts = {b: tuple(components(adj, vertices ^ b)) for b in bags}
    keys = [(b, c) for b in bags for c in parts[b]]
    assert len(keys) <= len(bags)*vertices.bit_count()
    reference = hidden(vertices, edges, cap)
    stats['tables'] += 1
    stats['keys'] += len(keys)

    def query(layer, b, f):
        return (b in parts and not b & ~f and not f & ~vertices
                and all(not c & f or (not c & ~f and (b, c) in layer)
                        for c in parts[b]))

    layer = set()
    for j in range(vertices.bit_count()+1):
        if j:
            new = {(b, c) for b, c in keys if any(
                d & c and not d & ~(b | c) and allows(edges, b, d, d | c)
                and query(layer, d, d | c) for d in bags)}
            assert layer <= new
            if new != layer:
                stats['strict layers'] += 1
                stats['last change'] = max(j, stats['last change'])
            layer = new
        assert all((b, b | c) in reference for b, c in layer)
        assert all(query(layer, b, f) for b, f in reference if (f & ~b).bit_count() <= j)
        stats['layers'] += 1

    for b, f in product(masks, repeat=2):
        got = query(layer, b, f)
        assert got == ((b, f) in reference), (adj, vertices, cap, b, f)
        stats['queries'] += 1
        stats['yes'] += got
        if b in parts and not b & ~f and any(c & f and c & ~f for c in parts[b]):
            assert not got
            stats['partial component'] += 1
    hidden.cache_clear()


def main():
    stats = Counter()
    for n in range(5):
        universe = (1 << n)-1
        pairs = tuple(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            graph = [e for i, e in enumerate(pairs) if code >> i & 1]
            adj = adjacency(n, graph)
            stats['graphs'] += 1
            for vertices in subsets(universe, 0):
                edges = frozenset(e for x, y in graph
                                  if not (e := (1 << x) | (1 << y)) & ~vertices)
                for cap in (1, 2, 3):
                    check(adj, vertices, edges, cap, stats)
    assert stats['partial component'] and stats['last change'] > 1
    print('induced sets through four', dict(sorted(stats.items())))
    path = Counter()
    for n in range(5, 9):
        edges = frozenset(3 << i for i in range(n-1))
        check(adjacency(n, ((i, i+1) for i in range(n-1))), (1 << n)-1, edges, 2, path)
    print('paths at width one', dict(sorted(path.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
