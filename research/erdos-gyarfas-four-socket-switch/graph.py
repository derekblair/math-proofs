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


