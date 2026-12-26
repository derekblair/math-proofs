"""Try every local restoration at two specified low vertices of a four-clique.

Vertices 0,1 are x,y and 2,3 are a,b. Vertex 4 is the unique
common outsider. The remaining outsiders are private to one center.
The graph away from the centers may be arbitrary on its remaining edges.
"""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from four_split import Q, adjacencies, pairs

CENTERS = frozenset([0, 1])
FAR = frozenset([2, 3])
W = 4
D = ({4, 5, 6}, {4, 7, 8})
LONE = {(0, 9), (1, 10)}


def hosts():
    # Enumerate exactly one common outsider for every pair at a center.
    fixed = set(pairs(Q)) | LONE | {(x, v) for x in CENTERS for v in D[x]}
    for xa, xb, ya, yb in product(*[sorted(D[x]) for x in (0, 0, 1, 1)]):
        if (xa == W) != (ya == W) or (xb == W) != (yb == W) or xa == xb == W:
            continue
        required = fixed | {(2, xa), (3, xb), (2, ya), (3, yb)}
        for x, p, q in [(0, xa, xb), (1, ya, yb)]:
            for contact in (W, p, q):
                required.update(pairs(D[x]-{contact}))
        remaining = sorted(set(pairs(range(4, 9)))-required)
        for mask in range(1 << len(remaining)):
            yield required | {e for i, e in enumerate(remaining) if mask >> i & 1}


def maximal(adj):
    for x in CENTERS:
        row = sorted(adj[x])
        for mask in range(1, 1 << len(row)):
            c = {x} | {v for i, v in enumerate(row) if mask >> i & 1}
            if all(v in adj[u] for u, v in pairs(c)) and not set.intersection(*(adj[v] for v in c)):
                yield c


def contact(adj, x, a):
    only, = D[x] & adj[a]
    return only


def third(adj, x, a):
    other, = D[x]-{W, contact(adj, x, a)}
    assert D[x]-{other} <= adj[other]
    return other


def choices(adj):
    if not adj[W] & FAR:
        for a, b in ((2, 3), (3, 2)):
            yield 'separate', {(0, 1), (0, a), (0, third(adj, 0, a)), (1, b), (1, third(adj, 1, b))}
    else:
        b, = FAR-adj[W]
        for x, y in ((0, 1), (1, 0)):
            u = contact(adj, x, b)
            common = {(x, W), (y, b), (y, third(adj, y, b))}
            if u in adj[W]:
                yield 'shared, adjacent', common | {(x, b)}
            else:
                yield 'shared, nonadjacent', common | {(x, u)}


def example():
    # Add one triangle on two members of a star in the line graph of K5.
    edges = list(pairs(range(5)))
    assert all(0 in edges[i] for i in Q)
    base = {(i, j) for i, j in pairs(range(10)) if set(edges[i]) & set(edges[j])}
    adj = adjacencies(11, base | {(2, 10), (3, 10)})
    live = [sum(bool(adj[x] & adj[y]) for y in adj[x]) for x in range(11)]
    assert live == [6, 6, 7, 7]+[6]*6+[2]
    fours = {frozenset(c) for c in combinations(range(11), 4)
             if all(v in adj[u] for u, v in pairs(c))}
    assert len(fours) == 5 and Q in fours
    assert all(sum(live[x] <= 6 for x in c) >= 2 for c in fours)
    for x in Q:
        for y in Q-{x}:
            # Neither the determining pair test nor the ordered pair test passes.
            assert any(not Q <= adj[z] for z in (adj[x] & adj[y])-Q)
            assert any(v in adj[u] for u, v in pairs(adj[x]-adj[y]))
    assert len(adj[10]) == 2
    print('example, live degrees on the star', live[:4])


def check_restoration(edges, cliques, restored):
    assert restored <= edges
    new = adjacencies(11, restored | {e for e in edges if not CENTERS.intersection(e)})
    assert all(not new[u] & new[v] for u, v in restored)
    assert all(any(u in c and v in c for u, v in restored) for c in cliques)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    example()
    counts = Counter()
    extra = 0
    seen = set()
    for edges in hosts():
        assert frozenset(edges) not in seen
        seen.add(frozenset(edges))
        adj = adjacencies(11, edges)
        cliques = list(maximal(adj))
        for kind, choice in choices(adj):
            restored = LONE | choice
            check_restoration(edges, cliques, restored)
            # SideChoice.select keeps xy whenever the two choices are disjoint.
            if (0, 1) not in restored:
                left, right = ({v for u, v in choice if u == x} for x in CENTERS)
                assert left.isdisjoint(right) == (kind == 'shared, nonadjacent')
                if left.isdisjoint(right):
                    check_restoration(edges, cliques, restored | {(0, 1)})
                    extra += 1
            counts[kind] += 1
    assert len(seen) == 1088
    assert counts == {'separate': 1152, 'shared, adjacent': 512, 'shared, nonadjacent': 512}
    assert extra == 512
    print('two-center graphs', len(seen))
    print('restorations', sorted(counts.items()))
    print('also checked with the optional center edge', extra)
