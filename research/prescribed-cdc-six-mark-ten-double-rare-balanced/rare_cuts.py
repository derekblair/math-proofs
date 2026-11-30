"""Two exact rare singleton cut predicates on a cubic tagged-tree core.

Tree nodes are integer IDs. Tags map collapsed tag leaf index to its controlled
mark pair, and ordinary maps each ordinary pendant leaf index to its own mark.
Only the two target-mark tags are free. This file leaves the graph search to
the caller; it checks the physical cut reduction on independent controls.
"""
from itertools import combinations
from random import Random

INF = 10**9

def rooted(tree, root):
    p = {root: None}
    order = [root]
    for a in order:
        for b in tree[a]:
            if b not in p:
                p[b] = a
                order.append(b)
    assert len(order) == len(tree)
    assert sum(map(len, tree.values())) == 2 * (len(tree) - 1)
    return p, order

def cut_dp(tree, pins):
    p, order = rooted(tree, next(iter(tree)))
    d = {}
    for u in reversed(order):
        d[u] = tuple(
            (INF if u in pins and pins[u] != s else 0) +
            sum(min(d[v][s], 1 + d[v][1-s]) for v in tree[u] if p.get(v) == u)
            for s in (0, 1))
    return min(d[order[0]])

def rare_quartet(tree, tags, ordinary, r):
    """Does some tree edge have a 0 and a 1 pin on both shores?"""
    pins = {u: 0 for u, e in tags.items() if r not in e}
    pins.update((u, int(v == r)) for u, v in ordinary.items())
    p, order = rooted(tree, next(iter(tree)))
    count = {u: [int(pins.get(u) == s) for s in (0, 1)] for u in order}
    for u in reversed(order[1:]):
        for s in (0, 1):
            count[p[u]][s] += count[u][s]
    t = count[order[0]]
    return any(all(0 < count[u][s] < t[s] for s in (0, 1)) for u in order[1:])

def original_cut(tree, tags, ordinary, r):
    """Separate implementation: fully expand every controlled cherry."""
    grown = {u: list(adj) for u,adj in tree.items()}
    pins = {u: int(v == r) for u,v in ordinary.items()}
    n = max(grown) + 1
    for v, e in tags.items():
        for k in e:
            grown[v].append(n)
            grown[n] = [v]
            pins[n] = int(r == k)
            n += 1
    return cut_dp(grown, pins)

def tree_from(seed, n):
    rng = Random(seed)
    edges = [(0, 1), (0, 2), (0, 3)]
    for u in range(4, 2*n-2, 2):
        idx = rng.randrange(len(edges))
        a,b = edges[idx]
        edges[idx:idx+1] = [(a,u),(b,u),(u,u+1)]
    tree = {}
    for a,b in edges:
        tree.setdefault(a,[]).append(b)
        tree.setdefault(b,[]).append(a)
    leaves = [v for v, adj in tree.items() if len(adj)==1]
    assert len(leaves)==n
    rng.shuffle(leaves)
    return tree, leaves

if __name__ == '__main__':
    E = list(combinations(range(6), 2))
    cut_patterns = ([(0,1),(0,2),(0,3),(1,2),(1,3)],
                    [(0,1),(0,2),(0,3),(1,4),(1,5)])
    passes = 0
    for z in range(1024):
        n = 10+z%10
        T,L = tree_from(17*z+3,n)
        for shape,M in enumerate(cut_patterns):
            support = [e for e in E if e not in M]
            tags = dict(zip(L[:10], support))
            rng = Random(113*z+shape)
            ords = {u:rng.randrange(6) for u in L[10:]}
            for rare in (0,1):
                q = rare_quartet(T,tags,ords,rare)
                c = original_cut(T,tags,ords,rare)
                assert q == (c>=4)
                passes+=q
    assert 0 < passes < 4096
    print('literal rare singleton checks',4096,'positive',passes)
