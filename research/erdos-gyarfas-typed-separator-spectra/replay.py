#!/usr/bin/env python3
"""Independent exact DFS controls; Python standard library only."""
from collections import Counter, deque

from itertools import combinations, product


def edge(g, a, b):
    assert a != b
    g.setdefault(a, set()).add(b)
    g.setdefault(b, set()).add(a)


def drop(g, a, b):
    g[a].remove(b)
    g[b].remove(a)


def forget(g, a):
    for b in tuple(g[a]):
        drop(g, a, b)
    del g[a]


def cycle(g, labels):
    for a, b in zip(labels, labels[1:] + labels[:1]):
        edge(g, a, b)


def paths(g, a, b):
    def walk(p):
        for n in g[p[-1]] - set(p):
            if n == b:
                yield p + [n]
            else:
                yield from walk(p + [n])
    return list(walk([a]))


def cycle_counts(g, maxlen=None):
    """Path minimum root and strict orientation remove duplicates."""
    maxlen = maxlen or len(g)
    labels = list(g)
    index = {v: i for i, v in enumerate(labels)}
    counts = Counter()
    for i, o in enumerate(labels):
        def visit(v, path, used):
            if len(path) >= 3 and o in g[v] and index[path[1]] < index[path[-1]]:
                counts[len(path)] += 1
            if len(path) == maxlen:
                return
            for w in g[v]:
                if index[w] > i and w not in used:
                    visit(w, path + [w], used | {w})
        visit(o, [o], {o})
    return counts


def bipartite(g):
    color = {}
    for v in g:
        if v in color:
            continue
        todo = deque([v])
        color[v] = 0
        while todo:
            u = todo.popleft()
            for w in g[u]:
                if w in color:
                    assert color[w] != color[u]
                else:
                    color[w] = 1 ^ color[u]
                    todo.append(w)
    return color


def connected(g):
    seen = set()
    todo = [next(iter(g))]
    while todo:
        v = todo.pop()
        if v not in seen:
            seen.add(v)
            todo.extend(g[v] - seen)
    return len(seen) == len(g)


def two_cycles(n, ports):
    g = {}
    for s in (0, 1):
        cycle(g, [(s, i) for i in range(n)])
    for i in ports:
        edge(g, (0, i), (1, i))
    return g


def compress(g, k):
    g = {v: set(adj) for v, adj in g.items()}
    drop(g, (0, k), (1, k))
    for s in (0, 1):
        t = (s, k)
        x, y = sorted(g[t])
        assert y not in g[x]
        forget(g, t)
        edge(g, x, y)
    return g


def dyad(k):
    return k >= 4 and k & (k - 1) == 0


def verify_articulation():
    # Each model shore C7 has the terminal path set {3,4}.
    h = {}
    cycle(h, list(range(7)))
    assert {len(p) - 1 for p in paths(h, 0, 3)} == {3, 4}
    art = {}
    for s in (0, 1):
        cycle(art, [(s, i) for i in range(7)])
        edge(art, "root", (s, 0))
        edge(art, "root", (s, 3))
    assert set(cycle_counts(art)) == {5, 6, 7}
    for d in (0, 1, 2):
        closure = {}
        for s in (0, 1):
            def label(i):
                return ("glue", i) if (i == 0 and d < 2) or (i == 3 and d < 1) else (s, i)
            cycle(closure, [label(i) for i in range(7)])
        if d >= 1:
            edge(closure, (0, 3), (1, 3))
        if d == 2:
            edge(closure, (0, 0), (1, 0))
        assert 8 in cycle_counts(closure)
    print("C7 articulation: input lengths 5,6,7; all three closures have C8")


def verify_subcubic():
    for r in (1, 2, 4, 8):
        h = {}
        cycle(h, list(range(10*r)))
        spectra = []
        t = (0, 2*r, 4*r)
        for a, b in combinations(t, 2):
            spectra.append({len(p)-1 for p in paths(h, a, b)})
        assert spectra == [{2*r,8*r},{4*r,6*r},{2*r,8*r}]
        expected = {10*r} | {p+q+2 for S in spectra for p,q in product(S, repeat=2)}
        assert not any(map(dyad, expected))
        g = two_cycles(10*r, t)
        observed = set(cycle_counts(g))
        assert observed == expected
        c = compress(g, 2*r)
        assert 8*r in cycle_counts(c)
        print(f"Subcubic r={r}: input lengths {sorted(observed)}; output contains C{8*r}")


# A Hamilton-cycle plus chord description of the Biggs–Smith graph.
OFFSETS = [
 16,24,-38,17,34,48,-19,41,-35,47,-20,34,-36,21,14,48,-16,-36,-43,
 28,-17,21,29,-43,46,-24,28,-38,-14,-50,-45,21,8,27,-21,20,-37,39,
 -34,-44,-8,38,-21,25,15,-34,18,-28,-41,36,8,-29,-21,-48,-28,-20,
 -47,14,-8,-15,-27,38,24,-48,-18,25,38,31,-25,24,-46,-14,28,11,21,
 35,-39,43,36,-38,14,50,43,36,-11,-36,-24,45,8,19,-25,38,20,-24,
 -14,-21,-8,44,-31,-38,-28,37
]


def cover():
    n = 102
    assert len(OFFSETS) == n
    bs = {}
    cycle(bs, list(range(n)))
    for i, x in enumerate(OFFSETS):
        j = (i+x) % n
        assert (j + OFFSETS[j]) % n == i
        edge(bs, i, j)
    assert all(len(e) == 3 for e in bs.values())
    assert not cycle_counts(bs, 8)
    g = {}
    for i in range(n):
        for j in bs[i]:
            edge(g, (i,0), (j,1))
            edge(g, (i,1), (j,0))
    assert connected(g) and len(g) == 204
    assert all(len(e) == 3 for e in g.values())
    bipartite(g)
    assert not cycle_counts(g, 8)
    return g


def graft(g, H, s, d, ports, base):
    assert connected(H)
    assert len(ports) == len(base)
    name = lambda v: ("graft",s,d,v)
    for a, adj in H.items():
        for b in adj:
            edge(g, name(a), name(b))
    for p, b in zip(ports, base):
        edge(g, name(p), (s,b))


def verify_cubic():
    H = cover()
    x = (0,0)
    y = sorted(H[x])[0]
    edge_removed = {v: set(adj) for v, adj in H.items()}
    drop(edge_removed, x,y)
    vertex_removed = {v: set(adj) for v, adj in H.items()}
    neighbors = sorted(H[x])
    forget(vertex_removed, x)
    g = two_cycles(10,(0,2,4))
    for s in (0,1):
        graft(g, edge_removed,s,0,[x,y],[1,6])
        graft(g, edge_removed,s,1,[x,y],[3,8])
        graft(g, vertex_removed,s,2,neighbors,[5,7,9])
    assert len(g) == 1242 and connected(g)
    assert all(len(adj) == 3 for adj in g.values())
    bipartite(g)
    assert cycle_counts(g, 8) == {6: 2}
    c = compress(g,2)
    assert len(c) == 1240 and connected(c)
    assert all(len(adj) == 3 for adj in c.values())
    assert cycle_counts(c, 8)[8] > 0
    print("Bipartite cubic witness n=1242: no C4/C8; cubic compressed n=1240: C8 present")


if __name__ == "__main__":
    verify_articulation()
    verify_subcubic()
    verify_cubic()
