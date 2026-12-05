#!/usr/bin/env python3
"""Independent literal perfect-matchings versus all tree colorings."""
from functools import lru_cache
from itertools import product
from random import Random


def actual_forest(t, stem, k):
    if isinstance(t, int):
        return {tuple(stem if i == t else 0 for i in range(k))}
    x, y = [i for i in range(1, 4) if i != stem]
    return {
        tuple(p ^ q for p, q in zip(a, b))
        for u, v in [(x, y), (y, x)]
        for a, b in product(actual_forest(t[0], u, k), actual_forest(t[1], v, k))
    }


def graph(t, k, wanted):
    lists = [[] for _ in range(k)]
    adj = []

    def vertex():
        old = len(adj)
        adj.append(0)
        return old

    def edge(a, b):
        assert a != b and not (adj[a] >> b & 1)
        adj[a] |= 1 << b
        adj[b] |= 1 << a

    def visit(tree):
        z = vertex()
        if isinstance(tree, int):
            lists[tree].append(z)
        else:
            a, b = map(visit, tree)
            edge(z, a)
            edge(z, b)
        return z

    visit(t)
    for g, l in enumerate(lists):
        prev = None
        first = None
        for port in l:
            u, v = vertex(), vertex()
            edge(u, v)
            edge(port, u)
            edge(port, v)
            if prev is not None:
                edge(prev, u)
            else:
                first = u
            prev = v
        if wanted >> g & 1:
            dummy = vertex()
            if first is not None:
                edge(dummy, first)
    assert all(a.bit_count() <= 3 for a in adj)
    return adj


def has_matching(adj):
    def verts(mask):
        while mask:
            bit = mask & -mask
            mask ^= bit
            yield bit.bit_length() - 1

    @lru_cache(None)
    def find(mask):
        if not mask:
            return True
        v = min(verts(mask), key=lambda i: (adj[i] & mask).bit_count())
        small = mask ^ (1 << v)
        return any(find(small ^ (1 << j)) for j in verts(adj[v] & mask))

    return len(adj) % 2 == 0 and find((1 << len(adj)) - 1)


def main():
    rng = Random(917311)
    checked = 0
    feasible = 0
    for loop in range(180):
        k = 1 + loop % 6
        pending = [rng.randrange(k) for _ in range(1 + (loop // 6) % 10)]
        while len(pending) > 1:
            a = pending.pop(rng.randrange(len(pending)))
            b = pending.pop(rng.randrange(len(pending)))
            pending.append((a, b))
        t = pending[0]
        f = {
            sum((v & 1) << i for i, v in enumerate(z))
            for z in actual_forest(t, 1, k)
        }
        for wanted in range(1 << k):
            got = has_matching(graph(t, k, wanted))
            assert got == (wanted in f)
            checked += 1
            feasible += got
    print('PASS tree/parity fixtures', checked, 'feasible', feasible)

if __name__ == '__main__':
    main()
