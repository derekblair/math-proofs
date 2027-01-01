"""Check the diameter-four promise in both directions under pair projection.

Projection allows extra cross arcs and arbitrary deletion of single copies.
The reverse construction uses only covers and deletes entire pairs. In both
directions compute the Hasse graph before removing any vertices.
"""

from collections import Counter, deque
from itertools import permutations

from jump_modulator_replay import orders, subsets


def paired(n, arcs):
    return {(2*i, 2*i+1) for i in range(n)} | {(2*i, 2*j+1) for i, j in arcs}


def project(n, edges):
    rel = {(x//2, y//2) for x, y in edges if x//2 != y//2}
    for k in range(n):
        rel |= {(i, j) for i in range(n) for j in range(n)
                if (i, k) in rel and (k, j) in rel}
    return rel


def hasse(n, rel):
    return {(x, y) for x, y in rel
            if not any((x, v) in rel and (v, y) in rel for v in range(n))}


def geometry(n, edges, deleted):
    """Check cycles and shortest-path diameters separately, including nonforests."""
    adj = {x: set() for x in range(n) if x not in deleted}
    for x, y in edges:
        if x in adj and y in adj:
            adj[x].add(y)
            adj[y].add(x)
    forest, diameter = True, 0
    for start in adj:
        dist = {start: 0}
        todo = deque([start])
        while todo:
            x = todo.popleft()
            for y in adj[x]:
                if y not in dist:
                    dist[y] = dist[x] + 1
                    todo.append(y)
        forest &= sum(len(adj[x]) for x in dist) == 2 * (len(dist) - 1)
        diameter = max(diameter, max(dist.values()))
    return forest, diameter


def uniform(covers, deleted):
    """Each nontrivial component must have a common tail or a common head."""
    edges = {(x, y) for x, y in covers if x not in deleted and y not in deleted}
    while edges:
        component = set(next(iter(edges)))
        while True:
            incident = {(x, y) for x, y in edges if x in component or y in component}
            vertices = {v for edge in incident for v in edge}
            if vertices == component:
                break
            component = vertices
        if len({x for x, _ in incident}) > 1 and len({y for _, y in incident}) > 1:
            return False
        edges -= incident
    return True


def forward(n, stats):
    count = 0
    for arcs in subsets(tuple(permutations(range(n), 2))):
        edges = paired(n, arcs)
        rel = project(n, edges)
        if any((i, i) in rel for i in range(n)):
            continue
        count += 1
        covers = hasse(n, rel)
        assert covers.issubset(arcs)
        for deleted in subsets(range(2*n)):
            stats['copy subsets'] += 1
            forest, diameter = geometry(2*n, edges, deleted)
            if not forest or diameter > 4:
                continue
            gone = {x//2 for x in deleted}
            assert len(gone) <= len(deleted) and uniform(covers, gone)
            stats['projections'] += 1
            stats['diameter four'] += diameter == 4
            stats['duplicates removed'] += len(gone) < len(deleted)
            stats['single-copy deletions present'] += 2*len(gone) > len(deleted)
            stats['input has shortcut'] += len(arcs) > len(covers)
    stats['DAGs'] += count
    return count


def reverse(n, stats):
    count = 0
    for rel in orders(n):
        count += 1
        covers = hasse(n, rel)
        edges = paired(n, covers)
        assert project(n, edges) == rel
        for gone in subsets(range(n)):
            stats['vertex subsets'] += 1
            doubled = {2*i+b for i in gone for b in range(2)}
            assert len(doubled) == 2*len(gone) and {x//2 for x in doubled} == set(gone)
            forest, diameter = geometry(2*n, edges, doubled)
            stars = uniform(covers, gone)
            assert stars == (forest and diameter <= 4)
            if stars:
                stats['lifts'] += 1
                stats['diameter four'] += diameter == 4
    stats['orders'] += count
    return count


def controls():
    # A directed chain has a mixed centre. An alternating path is not a star.
    for n, arcs in [(3, {(0, 1), (1, 2)}), (4, {(0, 1), (2, 1), (2, 3)})]:
        edges = paired(n, arcs)
        assert geometry(2*n, edges, ()) == (True, 5)
        assert not uniform(hasse(n, project(n, edges)), ())
    # The four cross edges form a square with four private pendant edges.
    square = paired(4, {(0, 2), (0, 3), (1, 2), (1, 3)})
    assert geometry(8, square, ()) == (False, 4)
    assert not uniform(hasse(4, project(4, square)), ())
    # Orientation need only be consistent within each component.
    mixed = {(0, 1), (0, 2), (3, 5), (4, 5)}
    assert uniform(mixed, ()) and geometry(12, paired(6, mixed), ()) == (True, 4)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    controls()
    stats = Counter()
    for n, expected in enumerate((1, 1, 3, 25, 543)):
        assert forward(n, stats) == expected
    print('all cross DAGs through four pairs', dict(sorted(stats.items())))
    stats = Counter()
    for n, expected in enumerate((1, 1, 3, 19, 219, 4231)):
        assert reverse(n, stats) == expected
    print('all labelled orders through five vertices', dict(sorted(stats.items())))
