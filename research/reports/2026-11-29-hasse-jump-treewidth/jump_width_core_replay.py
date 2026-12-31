"""Check exact degree-two reductions, reverse bag recovery and a separator obstruction.

The core is compactly renumbered before the detour search. The original
graph is used for tape extraction and verification. Only tests consult
permutations or a known width.
"""

from collections import Counter
from heapq import heapify, heappop, heappush
from itertools import combinations, product
from random import Random

from jump_width_completion_replay import exact_width, extract, measure
from jump_width_corridor_replay import recover
from jump_width_detour_replay import residual, separators
from jump_width_guide_replay import guide
from jump_width_holes_replay import adjacency, cycle_bound
from jump_width_profiles_replay import bits


def rows(n, edges):
    graph = {i: set() for i in range(n)}
    for a, b in edges:
        graph[a].add(b)
        graph[b].add(a)
    return graph


def eliminate(graph, v):
    later = graph.pop(v)
    for u in later:
        graph[u].update(later)
        graph[u].difference_update((v, u))
    return later


def reduce_graph(n, edges, stats):
    graph = rows(n, edges)
    queue = [(len(neighbours), v) for v, neighbours in graph.items()]
    heapify(queue)
    edits = []
    while queue:
        d, v = heappop(queue)
        if v not in graph or len(graph[v]) != d:
            continue
        # In particular, exhaust leaves before charging width two.
        if d > 2:
            break
        if d == 2:
            x, y = graph[v]
            stats['filled pairs'] += y not in graph[x]
        later = eliminate(graph, v)
        edits.append((v, later))
        stats[f'degree {d}'] += 1
        for u in later:
            heappush(queue, (len(graph[u]), u))
    assert all(len(adj) >= 3 for adj in graph.values())
    names = sorted(graph)
    code = {v: i for i, v in enumerate(names)}
    core = [(code[x], code[y]) for x in names for y in graph[x] if x < y]
    return names, core, edits


def restore(n, edges, stats):
    names, core, edits = reduce_graph(n, edges, stats)
    w, tape = recover(len(names), core, stats)
    assert measure(len(names), core, tape) == w
    bags = [set(names[i] for i in row) for _, row in tape]
    for v, later in reversed(edits):
        # The filled pair, singleton or empty set has a host in the
        # current decomposition. Attach the new bag as a leaf there.
        assert any(later <= b for b in bags)
        bags.append(later | {v})
        w = max(w, len(later))
    together = {e for b in bags for e in combinations(sorted(b), 2)}
    assert set(edges) <= together
    original = extract(range(n), edges, together)
    assert measure(n, edges, original) == w
    stats['original records'] += len(original)
    stats['nonempty cores'] += bool(names)
    return w, names, core


def subdivisions():
    rng = Random(1969102)
    stats = Counter()
    for k in (3, 4, 5, 6):
        for clique in (False, True):
            size = k+1 if clique else 2*k
            base = (list(combinations(range(size), 2)) if clique else
                    list(product(range(k), range(k, 2*k))))
            n, edges = size, []
            for x, y in base:
                count = rng.randrange(9, 21)
                strand = [x, *range(n, n+count), y]
                n += count
                edges.extend(zip(strand, strand[1:]))
            perm = list(range(n))
            rng.shuffle(perm)
            edges = [tuple(sorted((perm[x], perm[y]))) for x, y in edges]
            w, names, core = restore(n, edges, stats)
            assert w == k and set(names) == set(perm[:size])
            assert {(names[x], names[y]) for x, y in core} == {
                tuple(sorted((perm[x], perm[y]))) for x, y in base}
            stats['largest graph'] = max(stats['largest graph'], n)
            stats['graphs'] += 1
    print('subdivided cliques and bicliques', dict(sorted(stats.items())))


def obstruct(k, length):
    # Terminals 0,1. Each internal position becomes a pair of false
    # twins. Consecutive layers are completely joined.
    m = k//2
    layers, edges, n = [], [], 2
    for _ in range(m):
        strand = []
        prev = [0]
        for _ in range(length-1):
            pair = (n, n+1)
            n += 2
            edges.extend(product(prev, pair))
            strand.append(pair)
            prev = pair
        edges.extend(product(prev, [1]))
        layers.append(strand)
    extra = list(range(n, n+k-2))
    other = list(range(n+k-2, n+2*k-2))
    left = [*layers[0][0], *extra]
    edges.extend(product(left, other))
    n += 2*k-2
    graph = rows(n, edges)
    assert min(map(len, graph.values())) >= 3
    assert all(graph[u] == graph[v] for strand in layers for u, v in strand)

    # The biclique gives the lower bound by minimum degree. Independently
    # certify the upper bound by filling in this particular order.
    assert all(set(other) <= graph[x] for x in left)
    order = other + extra + [v for strand in layers for pair in strand for v in pair] + [0, 1]
    assert sorted(order) == list(range(n))
    assert max(len(eliminate(graph, v)) for v in order) == k
    stats = Counter()
    adj = adjacency(n, edges)
    h = cycle_bound(adj, guide(n, edges, k), stats)
    assert h == 2*length
    live = (1 << n)-1
    family = set()
    for choice in product(*layers):
        cut = sum(1 << i for pair in choice for i in pair)
        assert cut.bit_count() == 2*m <= k
        assert residual(adj, live ^ cut, 1, 2) is None
        assert all(residual(adj, (live ^ cut) | bit, 1, 2) is not None for bit in bits(cut))
        family.add(cut)
    assert len(family) == (length-1)**m
    if n <= 25:
        found = separators(adj, live, k, h, stats)
        assert family <= found
    if n <= 16:
        w, names, _ = restore(n, [tuple(sorted(e)) for e in edges], stats)
        assert w == k and len(names) == n
    print('obstruction k, length, n, measured h, terminal cuts, path searches',
          k, length, n, h, len(family), stats['path searches'])


def main():
    stats = Counter()
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
            w, _, _ = restore(n, edges, stats)
            assert w == exact_width(n, edges)
            stats['graphs'] += 1
    assert stats['graphs'] == 1100
    assert stats['filled pairs'] and stats['nonempty cores']
    print('all labelled graphs through five', dict(sorted(stats.items())))
    subdivisions()
    for k, length in ((4, 3), (4, 5), (5, 4), (6, 6), (7, 8), (8, 9)):
        obstruct(k, length)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
