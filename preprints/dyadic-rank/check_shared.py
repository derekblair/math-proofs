"""Finite checks for the materialized projection and scratch schedule.

Use the full rank-48 recursion on every projection product, including the
binary lift. Exercise the same archive, signed branches and integer references
as check_direct. The traversal keeps its own earlier checker.
"""
from collections import Counter
from contextlib import contextmanager
from functools import cache
from itertools import product
from random import Random

from check_archive import bank, c, search
from check_deferred import invert, stream
from check_direct import adc, costs, write
from check_tiled import coefficients, tile_cost


@cache
def square(d):
    """Padded square scratch and cursor steps, including the crop."""
    m = 4**((c(d)+1)//2)
    size, steps, h = 0, 2, 1
    while h < m:
        size, steps, h = size+50*h*h, 2+48*steps, h*4
    assert size <= 4*m*m
    return m*m+size, steps+2


@cache
def inverse(B, d):
    """Peak, pointer steps and the spare columns and transfers."""
    if d == 1:
        return 0, 2, 0, 0
    space, steps, cols, moves = inverse(B, d//2)
    area, jump = square(d)
    assert area <= 20*d*d
    price = 2*(B+1)*(2*B+1)
    work, traffic = tile_cost(B, d)
    return (31*d*d+max(space, area), 2+4*steps+18*jump,
            4*cols+3*(work-2*(B+1)*d*d+price),
            4*moves+3*(traffic-7*d*d+6))


def dimensions(B, x, s):
    assert 0 <= s <= x
    d, tiles = 2**c(s), (x+s-1)//s if s else 0
    area, steps, spare, unused = inverse(B, d)
    assert area <= 51*d*d and tiles*s <= 2*x
    work, moves = costs(B, c(s))
    size = 2*x*s + d*d + (tiles+2)*s*s
    if s:
        buf, jumps = square(s)
        area, steps = max(area, buf), steps+tiles*jumps
        charge, transfers = tile_cost(B, s)
        work, moves = work+tiles*charge, moves+tiles*transfers
    assert steps <= moves and area+size <= 1+256*x*s
    return area+size, steps+2, work-spare, moves-unused, size


class Stack:
    def __init__(self, n, size):
        self.L = c(2+256*n*n)
        self.data = [None]*size
        self.top = self.high = self.steps = 0
        self.cols = self.moves = 0

    @contextmanager
    def frame(self, size):
        start = self.top
        self.top = adc(self.L, start, size)
        assert self.top <= len(self.data) < 1 << self.L
        self.high = max(self.high, self.top)
        self.steps += 1
        yield start
        assert self.top == start+size
        self.data[start:self.top] = [None]*size
        end = adc(self.L, self.top, (1 << self.L)-1-size, 1)
        assert end >= 1 << self.L
        self.top = end-(1 << self.L)
        assert self.top == start
        self.steps += 1

    def store(self, start, x, y, fn):
        """Materialize now. The returned view reads only the completed buffer."""
        assert 0 <= start <= start+x*y <= self.top
        # Distinguish a reused slot from a still-live view of its predecessor.
        owner = object()
        for i, j in product(range(x), range(y)):
            k = start+i*y+j
            assert self.data[k] is None
            self.data[k] = owner, fn(i, j)

        def read(i, j):
            assert 0 <= i < x and 0 <= j < y
            k = start+i*y+j
            assert k < self.top and self.data[k] is not None
            assert self.data[k][0] is owner
            return self.data[k][1]
        return read


class Projection:
    def __init__(self, n, q, b, tensor, stats):
        side = 2**c(n)
        self.n, self.q = n, q
        self.p = q if q != 2 else next(a for a in bank(side+1) if a > side+16)
        self.B = max(b, c(search(side+18)))
        assert self.p <= 2**self.B
        self.mul = 4*(self.B+1)*self.B
        self.add = 2*(self.B+1)
        L, R, P = tensor
        inv = pow(16, -1, self.p)
        self.L, self.R = L, R
        self.P = [[a*inv % self.p for a in row] for row in P]
        self.stats = stats
        stats['banks'] += 1

    def tensor(self, a, d, A, C, out):
        if d == 1:
            with a.frame(0):
                self.stats['scalar_products'] += 1
                a.cols += self.mul
                a.moves += 3
                return a.store(out, 1, 1, lambda i, j: A(0, 0)*C(0, 0) % self.p)
        self.stats['tensor_nodes'] += 1
        h = d//4
        w = h*h
        with a.frame(50*w) as base:
            def mix(row, X, offset):
                def val(i, j):
                    return sum(t*X(i+h*(k//4), j+h*(k % 4))
                               for k, t in enumerate(row)) % self.p
                return a.store(offset, h, h, val)

            results = []
            for r in range(48):
                temp = base+48*w
                X = mix(self.L[r], A, temp)
                Y = mix(self.R[r], C, temp+w)
                results.append(self.tensor(a, h, X, Y, base+r*w))
                a.data[temp:temp+2*w] = [None]*(2*w)
                self.stats['children'] += 1

            def post(i, j):
                row = self.P[4*(i//h)+j//h]
                return sum(t*Z(i % h, j % h) for t, Z in zip(row, results, strict=True)) % self.p

            terms = (2*48*16+16*48)*w
            a.cols += terms*(self.mul+self.add)
            a.moves += terms*6
            return a.store(out, d, d, post)

    def crop(self, a, d, A, C, out):
        def pad(X):
            return lambda i, j: X(i, j) if max(i, j) < d else 0
        m = 4**((c(d)+1)//2)
        with a.frame(m*m) as offset:
            z = self.tensor(a, m, pad(A), pad(C), offset)
            a.moves += 2*d*d
            self.stats['crops'] += 1
            self.stats['low_bit'] += self.q == 2
            return a.store(out, d, d, lambda i, j: z(i, j) % self.q)

    def quadrant(self, a, d, A, out):
        q = self.q
        if d == 1:
            with a.frame(0):
                v = A(0, 0)
                a.cols += (2*self.B+1)*(self.mul+self.add)
                a.moves += 6*(2*self.B+1)
                return a.store(out, 1, 1, lambda i, j: pow(v, -1, q) if v else 0)
        h = d//2
        with a.frame(31*d*d) as base:
            slots = iter(base+k*d*d for k in range(1, 31))

            def mul(X, Y):
                return self.crop(a, d, X, Y, next(slots))

            def combine(X, Y, sign=-1, dest=None):
                a.cols += d*d*(self.mul+self.add)
                a.moves += 6*d*d
                return a.store(next(slots) if dest is None else dest, d, d,
                               lambda i, j: (X(i, j)+sign*Y(i, j)) % q)

            pending = []
            for k, (u, v) in enumerate(product((0, h), repeat=2)):
                child = self.quadrant(a, h, lambda i, j: A(u+i, v+j), base+k*h*h)
                def embed(i, j, u=u, v=v, child=child):
                    return child(i-v, j-u) if v <= i < v+h and u <= j < u+h else 0
                X = embed
                if k < 3:
                    pending.append((A, X))
                    A = combine(A, mul(mul(A, X), A))
            def unit(i, j):
                return int(i == j)
            while pending:
                H, U = pending.pop()
                L = combine(unit, mul(U, H))
                R = combine(unit, mul(H, U))
                X = combine(U, mul(mul(L, X), R), 1, None if pending else out)
            assert next(slots) == base+30*d*d
            return X

    def project(self, rows, ids, alpha):
        x, s, q, B = len(rows), len(ids), self.q, self.B
        d = 1 << c(s)
        size, steps, cols, moves, reserve = dimensions(B, x, s)
        a = Stack(self.n, size)
        with a.frame(reserve) as base:
            C = a.store(base, x, s, lambda i, j: rows[i][j] % q)
            offset = base+2*x*s
            U = self.quadrant(a, d, lambda i, j: C(ids[i], j) if max(i, j) < s else 0, offset)
            det, expected = invert([rows[i] for i in ids], q)
            assert det and all(U(i, j) == expected[i][j] for i, j in product(range(s), repeat=2))
            tiles = []
            step = s*s
            temp = reserve-2*step
            for i in range(0, x, s) if s else ():
                X = a.store(temp, s, s, lambda u, v: C(i+u, v) if i+u < x else 0)
                Y = a.store(temp+step, s, s, U)
                tiles.append(self.crop(a, s, X, Y, offset+d*d+len(tiles)*step))
                a.data[temp:temp+2*step] = [None]*(2*step)
                a.moves += step*7
                a.cols += step*self.add
            Z = a.store(base+x*s, x, s, lambda i, j: tiles[i//s](i % s, j))
            result = [[Z(i, j) for j in range(s)] for i in range(x)]
            assert all(Z(i, j) == sum(C(i, k)*expected[k][j] for k in range(s)) % q
                       for i, j in product(range(x), range(s)))
        assert (a.top, a.high, a.steps, a.cols, a.moves) == (0, size, steps, cols, moves)
        assert all(v is None for v in a.data)
        factor = 1+5*(1+(alpha+a.L+B)//(B+1))
        rate = 4*(8*B+148000)*12**(c(s)//2)
        assert cols+moves*(B+alpha+1)+steps*a.L <= 2*a.L+((2*B+1)+x*rate)*(self.mul+self.add)*factor
        self.stats.update(projections=1, no_winners=not s, tiled=len(tiles) > 1, pointer_steps=steps)
        return result


def opener(tensor):
    def open_tape(graph, archive, old, q, b, alpha, stats):
        directory, tape, L = archive
        engine = Projection(len(graph), q, b, tensor, stats)
        edges = {}
        for (src, dst, D, ids, code), ref in zip(directory, old, strict=True):
            base, s = code % (1 << L), len(ids)
            assert code >> L == len(src)*s
            rows = [[tape[adc(L, base, i*s+j)] for j in range(s)] for i in range(len(src))]
            Z = engine.project(rows, ids, alpha)
            assert all(Z[i][j]*D % q == ref[3][1][i][j] % q
                       for i, j in product(range(len(src)), range(s)))
            edges[src, dst] = [
                ({v: Z[i][j] for i, v in enumerate(src)},
                 {y: int(y in graph[src[ids[j]]]) for y in dst}) for j in range(s)]
        stats['openings'] += 1
        return edges
    return open_tape


def negative_controls():
    def reject(action):
        try:
            action()
        except AssertionError:
            return
        raise AssertionError('Invalid buffer access succeeded')

    stack = Stack(1, 1)
    with stack.frame(1):
        old = stack.store(0, 1, 1, lambda i, j: 3)
        assert old(0, 0) == 3
        reject(lambda: stack.store(0, 1, 1, old))
        reject(lambda: old(0, 1))
    reject(lambda: old(0, 0))
    with stack.frame(1):
        stack.store(0, 1, 1, lambda i, j: 3)
        reject(lambda: old(0, 0))

    def overflow():
        with Stack(1, 0).frame(1):
            pass
    reject(overflow)


def main():
    negative_controls()
    tensor, rng, stats = coefficients(), Random(18242), Counter()
    for s in [*range(257), *(2**j+e for j in range(9, 33) for e in (-1, 0, 1))]:
        for x, B in product((s, s+1, 2*s+1, 17*s), (1, 31, 64)):
            dimensions(B, x, s)
            stats['dimensions'] += 1
    for q in (2, 3, 11):
        engine = Projection(16, q, 4, tensor, stats)
        for s in (0, 1, 2, 3, 4, 5):
            basis = [[int(i == j) if i >= j else rng.randrange(q) for j in range(s)]
                     for i in reversed(range(s))]
            rows = [[rng.randrange(q) for _ in range(s)] for _ in range(s+1)]+basis
            engine.project(rows, list(range(s+1, 2*s+1)), 16)
            stats['permuted'] += 1
    opening = opener(tensor)
    for n in range(8):
        order = tuple(rng.sample(range(n), n))
        graph = [[j for j in order if i != j and rng.randrange(3)
                  for _ in range(1+rng.randrange(2))] for i in range(n)]
        for mode in ('off_diagonal', 'diagonal', 'inject'):
            stream(graph, order, tensor, rng, stats, mode, 16, prepare=write, opening=opening)
    for n in (5, 6, 7):
        graph = [[j for j in range(n) if j != i] for i in range(n)]
        stream(graph, tuple(range(n)), tensor, rng, stats, 'copies', 16, prepare=write, opening=opening)
    assert stats['children'] == 48*stats['tensor_nodes']
    assert stats['scalar_products'] == stats['crops']+47*stats['tensor_nodes']
    assert stats['banks'] == stats['openings']+3
    assert all(stats[k] for k in ('negative', 'low_bit', 'tiled', 'two_excluded', 'no_winners'))
    print('shared', stats)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
