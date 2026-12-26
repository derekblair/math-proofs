"""Finite checks for Sections 65–68. Run with python3 -B and assertions.

Exercise the two passes, padded quadrant recursion, blocked projection,
signed queries and copy normalization. The references are integer row
replacement, modular Gauss-Jordan and direct assignment enumeration.
"""
from collections import Counter
from functools import cache
from itertools import product
from random import Random

from check_archive import c, check
from check_deferred import invert, span, stream
from check_tiled import Field, coefficients, tile_cost


def adc(L, x, y, carry=0):
    assert 0 <= x < 1 << L and 0 <= y < 1 << L
    z = 0
    for j in range(L):
        carry, bit = divmod(((x >> j) & 1) + ((y >> j) & 1) + carry, 2)
        z |= bit << j
    return z | (carry << L)


def before(L, i, size):
    return adc(L, i, ((1 << L)-1) ^ size, 1) < 1 << L


def write(graph, order, alpha, stats, *, reserve=False):
    """The reserved variant maintains a second register during the length scan."""
    old = []
    check(graph, list(order), alpha, old)
    n = len(graph)
    H, k = c(n), c(max(1, n)+1)
    L = c(H*n*n+1)
    if reserve:
        alpha = max(alpha, c(H*n*n+2+256*n*n))
    high = extra = 0
    arrays, capacity, bits, r = [], 0, 0, 1
    for src, dst, D, (basis, _) in old:
        rows = [sum(1 << j for j in dst if j in graph[i]) for i in src]
        ids = [rows.index(v) for v in basis]
        block = [(x & v).bit_count() for x in rows for v in basis]
        arrays.append((tuple(src), tuple(dst), D, ids, block))
        capacity = adc(L, capacity, len(block))
        assert capacity < 1 << L
        if reserve:
            if before(L, high, len(block)):
                high = len(block)
            extra += 2*(L+1)
            assert high <= capacity
        r = max(r, len(ids))
        bits += len(block)*k + len(ids)*H + span(n, len(ids))
    if reserve:
        size = adc(alpha, capacity, high << 8, 1)
        assert high == max((len(a[-1]) for a in arrays), default=0)
        assert size == capacity+1+256*high <= H*n*r+1+256*n*r
        assert size < 1 << alpha
        extra += alpha+(2*alpha+1)
    data, directory, pos = [None]*capacity, [], 0
    fee = len(arrays)*(4*(alpha+L+1)+L)
    for src, dst, D, ids, block in arrays:
        m = len(block)
        directory.append((src, dst, D, ids, pos | (m << L)))
        i = 0
        while before(L, i, m):
            assert data[pos] is None and block[i] < 1 << k
            data[pos] = block[i]
            i, pos = adc(L, i, 1), adc(L, pos, 1)
            assert i <= m and pos <= capacity
            fee += k+alpha+1+k+L+1+3*L+1
        assert i == m
        fee += L+1
        stats['trailing_empty'] += m == 0 and pos == capacity
    J = 2*((1 << H)-1)
    assert J == len(directory) and pos == capacity <= H*n*r
    assert data == [u for *_, block in arrays for u in block]
    assert fee == capacity*(2*k+alpha+4*L+3)+J*(4*(alpha+L+1)+2*L+1)
    assert bits+capacity*k+J*2*L <= H*n*(H+2*r*k)+J*(span(n, r)+2*L)
    stats.update(writes=1, cells=capacity, fields=2*J, empty_buffers=not capacity)
    if reserve:
        assert extra == J*2*(L+1)+alpha+(2*alpha+1)
        assert extra <= (n+1)*(8*(L+1)+alpha+(2*alpha+1))
        stats.update(reservations=1, comparisons=J, reservation_fee=extra)
        return (directory, data, L, size), old
    return (directory, data, L), old


def quadrant(A, field):
    d, q = len(A), field.q
    if d == 1:
        return [[pow(A[0][0], -1, q) if A[0][0] else 0]]
    h = d//2
    unit = [[int(i == j) for j in range(d)] for i in range(d)]

    def combine(X, Y, sign=-1):
        return [[(X[i][j]+sign*Y[i][j]) % q for j in range(d)] for i in range(d)]

    def mul(X, Y):
        return field.grid(d, d, d, d, X, Y)

    pending = []
    for u, v in product((0, h), repeat=2):
        inv = quadrant([row[v:v+h] for row in A[u:u+h]], field)
        # The inverse of an off-diagonal block lives in the opposite quadrant.
        X = [[0]*d for _ in range(d)]
        for j, row in enumerate(inv):
            X[v+j][u:u+h] = row
        if u == v == h:
            break
        pending.append((A, X))
        A = combine(A, mul(mul(A, X), A))
    for A, U in reversed(pending):
        X = combine(U, mul(mul(combine(unit, mul(U, A)), X), combine(unit, mul(A, U))), 1)
    return X


def cropped(gram, field):
    s = len(gram)
    d = 1 << c(s)
    A = [[gram[i][j] % field.q if max(i, j) < s else 0 for j in range(d)]
         for i in range(d)]
    U = quadrant(A, field)
    return [row[:s] for row in U[:s]]


@cache
def costs(B, m):
    price = 2*(B+1)*(2*B+1)
    if m == 0:
        work, moves = (2*B+1)*price, 6*(2*B+1)
    else:
        work, moves = costs(B, m-1)
        d = 1 << m
        cost, transfers = tile_cost(B, d)
        layer = 7*(cost-d*d*2*(B+1))+(4*d*d+1)*price
        traffic = 7*(transfers-9*d*d)+38*d*d+6
        work, moves = 4*work+3*layer, 4*moves+3*traffic
    assert moves*(B+1) <= 5*work
    return work, moves


def check_rate(B, alpha, x, s, r):
    work, moves = costs(B, c(s))
    price = 2*(B+1)*(2*B+1)
    if s:
        tiles = (x+s-1)//s
        cost, transfers = tile_cost(B, s)
        work += tiles*cost
        moves += tiles*transfers
        assert 1 <= tiles and tiles*s <= 2*x
        assert work <= tiles*(8*B+148000)*48**(c(s)//2)*price
    growth = 12**(c(r)//2)
    assert growth**5 <= (2*r)**9
    factor = 1+5*(1+(alpha+B)//(B+1))
    limit = ((2*B+1)+x*4*(8*B+148000)*growth)*price
    assert work+moves*(B+alpha+1) <= work*factor <= limit*factor


def opener(tensor):
    def open_tape(graph, archive, old, q, b, alpha, stats):
        directory, tape, L = archive
        field = Field(1 << c(len(graph)), q, b, alpha, tensor, stats)
        edges = {}
        for (src, dst, D, ids, code), ref in zip(directory, old, strict=True):
            base, size = code % (1 << L), code >> L
            s, x = len(ids), len(src)
            assert size == x*s and base+size <= len(tape)
            C = [[tape[adc(L, base, i*s+j)] % q for j in range(s)] for i in range(x)]
            gram = [C[i] for i in ids]
            U = cropped(gram, field)
            det, expected = invert(gram, q)
            assert U == expected and det == D % q != 0
            Z = field.grid(s, x, s, s, C, U) if s else [[] for _ in src]
            for i, j in product(range(x), range(s)):
                assert Z[i][j]*det % q == ref[3][1][i][j] % q
            edges[src, dst] = [
                ({v: Z[i][j] for i, v in enumerate(src)},
                 {y: int(y in graph[src[ids[j]]]) for y in dst}) for j in range(s)]
            for i, y in product(src, dst):
                assert sum(f[i]*g[y] for f, g in edges[src, dst]) % q == (y in graph[i])
            stats.update(projections=1, reads=size, binary=q == 2, multi_tile=x > s > 0)
        stats['openings'] += 1
        return edges
    return open_tape


def main():
    stats, rng, tensor = Counter(), Random(18241), coefficients()
    for L in range(8):
        for i, m in product(range(1 << L), repeat=2):
            assert before(L, i, m) == (i < m)
            assert adc(L, i, m) == i+m
            stats['cursor_pairs'] += 1
    for s in [*range(257), *(2**j+delta for j in range(9, 33) for delta in (-1, 0, 1))]:
        for x, B, alpha in product({s, s+1, 2*s+1, 17*s}, (1, 31, 64), (0, 64)):
            check_rate(B, alpha, x, s, max(1, s))
            stats['rates'] += 1
    for q in (2, 3, 5, 11):
        field = Field(16, q, 4, 16, tensor, stats)
        for s in range(1, 10):
            # Row permutations force nonsingular matrices with singular leading panels.
            A = [[int(i == j) if i >= j else rng.randrange(q) for j in range(s)]
                 for i in reversed(range(s))]
            U = cropped(A, field)
            assert U == invert(A, q)[1]
            x = 2*s+1
            Z = [[rng.randrange(q) for _ in range(s)] for _ in range(x)]
            C = field.grid(s, x, s, s, Z, A)
            assert field.grid(s, x, s, s, C, U) == Z
            stats['permuted'] += 1
    for q in (2, 3):
        field = Field(4, q, 3, 16, tensor, stats)
        for values in product(range(q), repeat=4):
            A = [list(values[:2]), list(values[2:])]
            G = cropped(A, field)
            def mul(X, Y):
                return field.grid(2, 2, 2, 2, X, Y)
            assert mul(mul(A, G), A) == A and mul(mul(G, A), G) == G
            stats['reflexive'] += 1
    opening = opener(tensor)
    for n, case in product(range(8), range(3)):
        order = tuple(rng.sample(range(n), n))
        graph = [[j for j in order if j != i and rng.randrange(4) <= case
                  for _ in range(rng.randrange(1, 4))] for i in range(n)]
        for mode in ('off_diagonal', 'inject', 'diagonal'):
            if mode == 'diagonal':
                for i in order:
                    if rng.randrange(2):
                        graph[i].append(i)
            stream(graph, order, tensor, rng, stats, mode, (0, 16, 64)[case],
                   prepare=write, opening=opening)
    for n in (5, 6, 7):
        graph = [[j for j in range(n) if i != j] for i in range(n)]
        stream(graph, tuple(range(n)), tensor, rng, stats, 'copies', 16,
               prepare=write, opening=opening)
    assert all(stats[k] for k in ('negative', 'binary', 'two_excluded', 'multi_tile',
                                  'trailing_empty', 'empty_buffers', 'edge_sets'))
    print('direct', stats)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
