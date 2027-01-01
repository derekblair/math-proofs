"""Independent integer checks for deferred projection. Run with python3 -B.

Use the earlier checker to select the basis and supply an integer reference.
Only positions, determinants and contiguous counts survive in the new format.
Modular Gauss-Jordan supplies a separate check of the scaled adjugates.
"""
from collections import Counter
from itertools import permutations, product
from math import factorial, prod
from random import Random

from check_archive import bank, c, check, determinant, recover, search, vote
from check_measured import extend, sieve
from check_tiled import Field, coefficients


def invert(gram, q):
    size = len(gram)
    a = [[x % q for x in row] + [int(i == j) for j in range(size)]
         for i, row in enumerate(gram)]
    det = 1
    for i in range(size):
        pivot = next((j for j in range(i, size) if a[j][i]), None)
        if pivot is None:
            return 0, None
        if pivot != i:
            det = -det
            a[i], a[pivot] = a[pivot], a[i]
        det = det*a[i][i] % q
        inv = pow(a[i][i], -1, q)
        a[i] = [inv*x % q for x in a[i]]
        for j in range(size):
            if j != i:
                a[j] = [(x-a[j][i]*y) % q for x, y in zip(a[j], a[i], strict=True)]
    return det, [row[size:] for row in a]


def span(n, s):
    return (c(s+1)+c(n))*(s+1)+2


def pass_fee(k, alpha, blocks, words):
    L = c(words+1)
    return words*(k+alpha+1+k+L+1+2*L) + blocks*(2*(L+alpha+1)+L)


def store(graph, order, alpha, stats):
    old, headers, data = [], [], []
    check(graph, list(order), alpha, old)
    n = len(graph)
    H, k = c(n), c(max(1, n)+1)
    rank, used = 1, 0
    for src, dst, D, (basis, _) in old:
        masks = [sum(1 << j for j in dst if j in graph[i]) for i in src]
        ids = [masks.index(row) for row in basis]
        x, s = len(src), len(ids)
        assert s <= x and len(set(ids)) == s
        rank = max(rank, s)
        headers.append((tuple(src), tuple(dst), D, ids, len(data), x*s))
        data.extend((row & masks[i]).bit_count() for row in masks for i in ids)
        used += H*s + span(n, s) + k*x*s
        stats['zero_width'] += s == 0
    count = 2*(2**H-1)
    assert len(headers) == count
    assert len(data) <= H*n*rank
    assert used <= H*n*(H+rank*k)+count*span(n, rank)
    assert all(0 <= x < 2**k for x in data)
    L = c(len(data)+1)
    tape = sum(x << (k*i) for i, x in enumerate(data))
    index, end = [], 0
    moves = 0
    for src, dst, D, ids, start, size in headers:
        assert end == start and start+size < 2**L
        end = start+size
        code = start + (size << L)
        assert code < 2**(2*L)
        index.append((src, dst, D, ids, code))
        offset, length = code % (1 << L), code >> L
        moves += 2*(L+alpha+1) + L
        for i in range(length):
            assert offset+i < 2**L
            assert (tape >> (k*(offset+i))) % (1 << k) == data[start+i]
            moves += (k+alpha+1)+(k+L+1)+2*L
    assert end == len(data)
    assert moves == pass_fee(k, alpha, count, end) <= pass_fee(k, alpha, count, H*n*rank)
    assert used+2*L*count <= H*n*(H+rank*k)+count*(span(n, rank)+2*c(H*n*rank+1))
    stats.update(hosts=1, blocks=count, words=end, empty_tapes=not end)
    return (index, tape, L, k, rank), old


def fees(n, b, alpha, x, y, s, rank, traffic):
    H, k = c(n), c(max(1, n)+1)
    mul = 4*(b+1)*b
    mac = mul+2*(b+1)
    reduction = 4*(b+1)*k
    cube = reduction+b+(2*b+3)*mul+2*(b+1)
    read = k+alpha+1
    scale = mul+3*(b+alpha+1)
    binary = (2*H+1)*traffic+b+alpha+1

    def reciprocal(d):
        return 4*(b+1)*span(n, d)+2*b*mul+span(n, d)+alpha+1

    feed = s*s*reduction+b+22*s**3*cube+x*(s*reduction+s*s*mac)
    cost = (feed+(s*s+x*s)*read+reciprocal(s)+s*(H+alpha+1)
            + x*s*scale+s*y*binary)
    rate = 2*rank*reduction+rank*rank*(22*cube+mac)
    assert feed <= b+x*rate
    source = rate+2*rank*read+H+alpha+1+rank*scale
    fixed, target = b+reciprocal(rank), rank*binary
    assert cost <= fixed+x*source+y*target
    return cost, fixed, source+target, binary


def open_counts(graph, archive, old, q, b, alpha, stats):
    index, tape, L, k, rank = archive
    n, m = len(graph), sum(map(len, graph))
    H = c(n)
    setup = (H+1)*((n+m)*(4*H+2)+n*(2*H+1))+len(index)
    traffic = 1+3*c(n+setup+1)
    _, fixed, rate, binary = fees(n, b, alpha, 0, 0, 0, rank, traffic)
    cost = len(index)*traffic+n*binary
    edges = {}
    for (src, dst, D, ids, code), ref in zip(index, old, strict=True):
        x, y, s = len(src), len(dst), len(ids)
        start, size = code % (1 << L), code >> L
        assert size == x*s
        values = [(tape >> (k*(start+i))) % (1 << k) for i in range(size)]
        rect = [values[i*s:(i+1)*s] for i in range(x)]
        gram = [rect[i] for i in ids]
        det, inverse = invert(gram, q)
        assert det == D % q != 0
        adj = [[det*a % q for a in row] for row in inverse]
        columns = []
        for j in range(s):
            f = {}
            for i, row in enumerate(rect):
                num = sum(a*adj[l][j] for l, a in enumerate(row)) % q
                assert num == ref[3][1][i][j] % q
                stats['negative_numerators'] += ref[3][1][i][j] < 0
                f[src[i]] = num*pow(D, -1, q) % q
            g = {i: int(i in graph[src[ids[j]]]) for i in dst}
            columns.append((f, g))
        for i, j in product(src, dst):
            assert sum(f[i]*g[j] for f, g in columns) % q == (j in graph[i])
        edges[src, dst] = columns
        cost += fees(n, b, alpha, x, y, s, rank, traffic)[0]
        stats['projections'] += 1
    assert cost <= n*binary+H*n*rate+len(index)*(fixed+traffic)
    stats.update(openings=1, binary=q == 2)
    return edges


def stream(graph, order, tensor, rng, stats, mode, alpha, *, prepare=store, opening=open_counts):
    n = len(order)
    inject, copies = mode in ('inject', 'copies'), mode == 'copies'
    p = 3
    M = 1 if copies else 2
    u, v, *rows = [[1 if copies else rng.randint(-M, M) for _ in order] for _ in range(p+2)]
    A = [[int(j in row) for j in range(n)] for row in graph]
    archive, old = prepare(graph, order, alpha, stats)
    D = prod(row[2] for row in archive[0])
    radius = (M*n)**(p+2)
    qs = [q for q in bank(n) if D % q][:c(2*radius+1)]
    assert len(qs) == c(2*radius+1)
    stats['two_excluded'] += D % 2 == 0
    b = c(search(2+(c(n)+c(M))*(2+p)+2*c(n)**2*n))
    residues = []
    for q in qs:
        assert q <= 2**b
        edge = opening(graph, archive, old, q, b, alpha, stats)
        field = Field(n, q, b, alpha, tensor, stats)

        def leaf(zs):
            paths = [extend(A, A, edge, edge, z, order, q) for z in zs]
            val = fee = 0
            for x, y in edge:
                term, price = field.cross(x, y, [a[x, y] for _, a, _ in paths], u, v)
                val += term
                fee += price
            if mode == 'diagonal':
                val += sum(u[i]*v[i]*prod(B[i][i] for B, _, _ in paths) for i in order)
            return val % q, fee

        residues.append((sieve(rows, leaf, q, b, n) if inject else leaf(rows))[0])
    total = recover(radius, qs, residues)
    tuples = permutations(order, 2+p) if inject else product(order, repeat=2+p)
    expected, images = 0, set()
    for x, y, *zs in tuples:
        if mode != 'diagonal' and x == y:
            continue
        if all(A[x][i]*A[i][y] for i in zs):
            expected += u[x]*v[y]*prod(w[i] for w, i in zip(rows, zs, strict=True))
            if copies:
                images.add(frozenset(tuple(sorted((a, i))) for a in (x, y) for i in zs))
    assert total == expected
    stats.update({mode: 1, 'negative': total < 0})
    if copies:
        assert divmod(total, 2*factorial(p)) == (len(images), 0)
        stats['edge_sets'] += len(images)


def exhaustive(stats):
    # Every full-row-rank binary basis of width at most four, and
    # every extra binary row. Compare even off the rational row span.
    for n in range(5):
        rows = range(1 << n)
        for s in range(n+1):
            for basis in permutations(range(1, 1 << n), s):
                gram = [[(i & j).bit_count() for j in basis] for i in basis]
                D = determinant(gram)
                if not D:
                    continue
                stats['bases'] += 1
                tests = []
                for row in rows:
                    z = [(i & row).bit_count() for i in basis]
                    tests.append((z, [determinant(gram[:j]+[z]+gram[j+1:]) for j in range(s)]))
                for q in (2, 3, 5, 7, 11):
                    det, inverse = invert(gram, q)
                    assert D % q == det
                    if det == 0:
                        stats['singular'] += 1
                        continue
                    for z, expected in tests:
                        for j, exact in enumerate(expected):
                            coeff = sum(a*inverse[l][j] for l, a in enumerate(z)) % q
                            assert coeff*det % q == exact % q
                        stats['test_rows'] += 1


def main():
    stats, rng, tensor = Counter(), Random(18240), coefficients()
    exhaustive(stats)
    for j in range(33):
        for words in (2**j-1, 2**j, 2**j+1):
            L = c(words+1)
            for pos in {0, words//2, words}:
                size = words-pos
                code = pos + (size << L)
                assert code < 2**(2*L) and divmod(code, 2**L) == (size, pos)
                assert pass_fee(8, 16, 4, words) <= pass_fee(8, 16, 4, words+1)
                stats['boundary'] += 1
    for n in range(1, 129):
        for d in range(n+1):
            assert vote(d, n) <= vote(d+1, n)
            for alpha in (0, 64):
                for x in {d, n}:
                    for r in {max(1, d), n}:
                        fees(n, c(n+1), alpha, x, n-x, d, r, 25)
                        stats['fees'] += 1
    for n, case in product(range(8), range(3)):
        order = tuple(rng.sample(range(n), n))
        graph = [[j for j in order if j != i and rng.randrange(4) <= case
                  for _ in range(1+rng.randrange(3))] for i in range(n)]
        for mode in ('off_diagonal', 'inject', 'diagonal'):
            if mode == 'diagonal':
                for i in order:
                    if rng.randrange(2):
                        graph[i].append(i)
            stream(graph, order, tensor, rng, stats, mode, (0, 16, 64)[case])
    cycle = [[3, 4], [3, 5], [4, 5], [0, 1], [0, 2], [1, 2]]
    complete = [[j for j in range(6) if i != j] for i in range(6)]
    for graph in (cycle, complete):
        stream(graph, tuple(range(6)), tensor, rng, stats, 'copies', 16)
    graph = [[3, 4], [4], [3], [1], [2], []]
    stream(graph, tuple(range(6)), tensor, rng, stats, 'off_diagonal', 0)
    assert all(stats[k] for k in ('negative', 'negative_numerators', 'two_excluded',
                                  'binary', 'zero_width', 'empty_tapes', 'edge_sets'))
    print('deferred', stats)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
