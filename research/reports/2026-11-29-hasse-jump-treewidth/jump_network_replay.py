"""Compare the matrix emitter with named families, then test full clique flows."""

from collections import Counter
from itertools import combinations, permutations, product
from math import comb

from jump_modulator_replay import subsets
from jump_prime_batch_replay import csize


def fields(k, n):
    B = k*n*n + 1
    A = B*n + n*n
    C = k*A + 1
    U = k*k*(1+C)*A + 1
    H = 2*k*k*n*n + 2*k*k + 3
    Q = 1 + k*k*n*n + k*k*(U+1) + 2*k*k*n + k*n
    W = Q*(U+k*(1+C)*A) + 1
    return B, C, U, H, W


def emit(k, ps, spec, key):
    B, C, U, H, W = spec
    m = len(ps)
    K = 1+2*m+k
    kind, a, x, y = key

    def v(i):
        return B*(i+1)+(i+1)**2

    if kind == 0:
        return 0, 1, W*(H+2*m)+U
    if kind == 1:
        return 1+a, 1+m+a, 2*W+v(x)+C*v(y)
    if kind == 2:
        return 1+a, 2+a if a+1 < m else K, W*(H+2*(m-1-a))+x
    if kind == 3:
        return 1+m+a, 1+2*m+ps[a][0], W+v(x)
    if kind == 4:
        return 1+m+a, 1+2*m+ps[a][1], W+C*v(x)
    assert kind == 5
    return 1+2*m+a, K, W*(k-1)+(k-1-a+C*a)*v(x)


def keys(k, n, m, U, arcs):
    yield 0, 0, 0, 0
    for a in range(m):
        for x, y in arcs:
            yield 1, a, x, y
    for a in range(m):
        for q in range(U+1):
            yield 2, a, q, 0
    for kind in (3, 4, 5):
        for a in range(k if kind == 5 else m):
            for x in range(n):
                yield kind, a, x, 0


def named(k, n, edges):
    # Follow the injectors in order, using names for destinations and
    # counting left and right occurrences directly for each selector.
    ps = list(combinations(range(k), 2))
    m = len(ps)
    B, C, U, H, W = fields(k, n)
    codes = [i*(B+i) for i in range(1, n+1)]
    inject = list(range(1, m+1))
    pair = list(range(m+1, 2*m+1))
    colour = list(range(2*m+1, 2*m+1+k))
    sink = colour[-1]+1
    yield 0, (0, inject[0], W*H+2*m*W+U)
    for a, (i, j) in enumerate(ps):
        for x, y in edges:
            yield 1, (inject[a], pair[a], W+codes[x]+W+C*codes[y])
        end = (inject+[sink])[a+1]
        for q in range(U+1):
            yield 2, (inject[a], end, W*H+2*W*len(ps[a+1:])+q)
        for z in codes:
            yield 3, (pair[a], colour[i], W+z)
            yield 4, (pair[a], colour[j], W+C*z)
    for i in range(k):
        for z in codes:
            d = sum(W+z for x, _ in ps if i == x) + sum(W+C*z for _, y in ps if i == y)
            yield 5, (colour[i], sink, d)


def packet(k, n, bits, stats):
    es = {(x, y) for x, y in bits if x != y}
    directed = es | {(y, x) for x, y in es}
    ps = [(i, j) for i, j in product(range(k), repeat=2) if i < j]
    arcs = [(x, y) for x, y in product(range(n), repeat=2)
            if x != y and ((x, y) in bits or (y, x) in bits)]
    spec = fields(k, n)
    _, _, U, H, W = spec
    m, K = len(ps), k*k+1
    assert m == comb(k, 2) and K == 1+2*m+k
    by_kind = Counter(named(k, n, directed))
    rows = []
    for key in keys(k, n, m, U, arcs):
        row = emit(k, ps, spec, key)
        assert by_kind[key[0], row] == 1
        del by_kind[key[0], row]
        a, b, d = row
        assert 0 <= a < b <= K and d > 0
        rows.append(row)
        stats[f'kind {key[0]}'] += 1
    assert not by_kind
    T = W*(H+2*m)+U
    D = 2+K+(T+1+sum(d for _, _, d in rows))+n
    assert rows[0][-1] == T and D <= (2*(k+1)*(n+1)**2)**56
    assert sum(d % W for _, _, d in rows) < W
    assert csize((k, D, K, T, rows)) <= D*(3*D+6)+4*D+9
    stats['packets'] += 1
    stats['largest list'] = max(stats['largest list'], len(rows))
    stats['loops'] += any(x == y for x, y in bits)
    stats['asymmetric'] += len(es) != len(directed)


def flow(k, n, vs, stats):
    """Visit just the items selected by a clique, including the last carry."""
    ps = list(combinations(range(k), 2))
    spec = fields(k, n)
    _, _, carry, _, W = spec
    balance = Counter()

    def take(*key):
        a, b, d = emit(k, ps, spec, key)
        balance[a] -= d
        balance[b] += d
        return d

    T = take(0, 0, 0, 0)
    for a, (i, j) in enumerate(ps):
        carry -= take(1, a, vs[i], vs[j])-2*W
        assert 0 <= carry <= spec[2]
        take(2, a, carry, 0)
        take(3, a, vs[i], 0)
        take(4, a, vs[j], 0)
    for i, x in enumerate(vs):
        take(5, i, x, 0)
    assert balance == Counter({0: -T, k*k+1: T})
    stats['balanced choices'] += 1


def main():
    # The seven synthetic keys in JumpStarAudit exercise both carry destinations.
    names = [(0,0,0,0),(1,1,0,1),(2,1,3,0),(2,2,3,0),(3,1,0,0),(4,1,1,0),(5,1,0,0)]
    ps = list(combinations(range(3), 2))
    assert [emit(3, ps, (5,7,11,13,17), key) for key in names] == [
        (0,1,334),(2,5,138),(2,3,258),(3,10,224),(5,7,23),(5,9,115),(8,10,82)]
    stats = Counter()
    for k in (2, 3, 4):
        for n in range(2 if k == 4 else 3):
            for bits in subsets(list(product(range(n), repeat=2))):
                packet(k, n, bits, stats)
    packet(2, 3, ((0, 1), (1, 2), (2, 0)), stats)
    for n in range(6):
        for edges in subsets(list(combinations(range(n), 2))):
            both = set(edges) | {(y, x) for x, y in edges}
            for k in range(2, n+1):
                for vs in permutations(range(n), k):
                    if all(xy in both for xy in combinations(vs, 2)):
                        flow(k, n, vs, stats)
    print(dict(sorted(stats.items())))


if __name__ == '__main__':
    main()
