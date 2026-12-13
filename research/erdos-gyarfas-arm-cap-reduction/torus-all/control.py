"""Exact short-vector and finite Hermite-normal-form controls."""
from collections import Counter
from itertools import combinations, product
import json, sys

emit_witnesses = sys.argv[1:] == ["--witnesses"]
assert not sys.argv[1:] or emit_witnesses

def report(*args):
    if not emit_witnesses:
        print(*args)

def witness(x):
    if emit_witnesses:
        print(json.dumps(x, separators=(",", ":")) )


def norm(i, j):
    return max(abs(i), abs(j), abs(i+j))


def neighbors(p):
    color, i, j = p
    s = 2*color - 1
    return [(1-color, i, j), (1-color, i+s, j), (1-color, i, j+s)]


hexagon = [(i, j) for i, j in product(range(-4, 5), repeat=2) if norm(i, j) <= 4]
assert max(abs(x*v-y*u) for x, y in hexagon for u, v in hexagon) == 16
report('exact maximum short-period determinant 16')

origin = (0, 0, 0)
tested = 0
for x, y in product(range(-3, 4), repeat=2):
    if (x, y) <= (0, 0) or norm(x, y) != 3:
        continue
    end = (0, x, y)
    shifts = ((x, y), (-x, -y))

    def seek(p):
        if len(p) == 9:
            return p if p[-1] == end else None
        for u in neighbors(p[-1]):
            if u in p or u == end and len(p) < 8:
                continue
            if any(c == u[0] and (u[1]-i, u[2]-j) in shifts
                   and not (q == origin and u == end) for q in p for c, i, j in (q,)):
                continue
            r = seek(p + [u])
            if r:
                return r
        return None

    path = seek([origin])
    assert path is not None and len(path) == 9 and path[-1] == end
    assert len(set(path)) == 9 and all(v in neighbors(u) for u, v in zip(path, path[1:]))
    assert [(u,v) for u,v in combinations(path, 2)
            if u[0] == v[0] and (u[1]-v[1],u[2]-v[2]) in shifts] == [(origin,end)]
    witness({'period':[x,y],'walk':path})
    tested += 1
report('sign-normalized norm-three wrap paths', tested)
assert tested == 9

n_hnf, accepted = 0, 0
order_count = Counter()
for a in range(1, 17):
    for d in range(1, 16//a+1):
        for b in range(a):
            n_hnf += 1

            def can(x, y):
                q, r = divmod(y, d)
                return ((x-q*b) % a, r)

            if any(can(i, j) == (0, 0) for i, j in hexagon if 0 < norm(i, j) <= 2):
                continue
            V = [(s, i, j) for s, i, j in product(range(2), range(a), range(d))]
            number = {v: i for i, v in enumerate(V)}
            G = [[number[(t, *can(x, y))] for t, x, y in neighbors(v)] for v in V]
            assert len(V) >= 14 and all(len(set(A)) == 3 for A in G)
            assert all(v in G[u] and V[u][0] != V[v][0] for v,A in enumerate(G) for u in A)
            assert all(len(set(A) & set(B)) <= 1 for A,B in combinations(G, 2))

            def go(v, mask, depth):
                if depth == 8:
                    return [v] if 0 in G[v] else None
                for u in G[v]:
                    if mask & 1 << u:
                        continue
                    out = go(u, mask | 1 << u, depth+1)
                    if out is not None:
                        return [v] + out
                return None

            cyc = go(0, 1, 1)
            assert cyc and len(set(cyc)) == len(cyc) == 8
            assert all(v in G[u] for u,v in zip(cyc,cyc[1:]+cyc[:1]))
            witness({'hnf':[a,b,d],'cycle':[V[i] for i in cyc]})
            accepted += 1
            order_count[len(V)] += 1
report('HNF lattices', n_hnf, 'girth-compatible C8 quotients', accepted)
report('quotients by order', sorted(order_count.items()))
assert n_hnf == 220 and accepted == 97
