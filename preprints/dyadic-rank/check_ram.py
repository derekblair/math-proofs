"""Finite address, value and cost checks for the projection pass.

Run with python3 -B. Keep arbitrary old words in every reused slot.
Tags are a test oracle for stale reads, outside the word count.
"""
from collections import Counter
from contextlib import contextmanager
from itertools import product
from random import Random

from check_archive import c
from check_deferred import invert
from check_direct import adc, write
from check_shared import Projection, dimensions, inverse, square
from check_tiled import coefficients, tile_cost


def push(L, cap, x, n):
    top = adc(L, x, n)
    if top >= 1 << L or adc(L, cap, (1 << L)-1-top, 1) < 1 << L:
        return None
    return top, 2*L+3


def pop(L, x, n):
    u = adc(L, x, (1 << L)-1-n, 1)
    return (u-(1 << L), L+2) if u >= 1 << L else None


class Ram:
    def __init__(self, L, base, cap):
        assert cap < 1 << L
        self.L, self.base, self.cap = L, base, cap
        self.trace = []
        self.accesses = 0
        self.data = [2**31+i for i in range(base+cap+3)]
        self.tags = [None]*len(self.data)
        self.top = self.high = self.steps = self.bill = self.cols = self.moves = 0

    @contextmanager
    def frame(self, size):
        x = self.top
        step = push(self.L, self.cap, x, size)
        assert step is not None
        self.top, fee = step
        self.high = max(self.high, self.top)
        self.bill += fee
        self.steps += 1
        self.trace.append(("push", size))
        yield self.base+x
        assert self.top == x+size
        self.top, fee = pop(self.L, self.top, size)
        self.bill += fee
        self.steps += 1
        assert self.top == x
        self.trace.append(("pop", size))

    def store(self, start, x, y, f):
        assert 0 <= start <= start+x*y <= self.base+self.top
        tag = object()
        for i, j in product(range(x), range(y)):
            k = start+i*y+j
            self.data[k], self.tags[k] = f(i, j), tag
            self.accesses += 1

        def read(i, j):
            assert 0 <= i < x and 0 <= j < y
            k = start+i*y+j
            assert k < self.base+self.top and self.tags[k] is tag
            self.accesses += 1
            return self.data[k]
        return read


class Engine(Projection):
    def tensor(self, a, d, A, C, out):
        if d == 1:
            return super().tensor(a, d, A, C, out)
        h = d//4
        w = h*h
        with a.frame(50*w) as z:
            def mix(row, M, dest):
                return a.store(dest, h, h, lambda i, j: sum(
                    t*M(i+h*(k//4), j+h*(k % 4)) for k, t in enumerate(row)) % self.p)

            saved = []
            for i in range(48):
                X = mix(self.L[i], A, z+48*w)
                Y = mix(self.R[i], C, z+49*w)
                saved.append(self.tensor(a, h, X, Y, z+i*w))
            a.cols += 2304*w*(self.mul+self.add)
            a.moves += 2304*w*6
            self.stats['tensor_nodes'] += 1

            def post(i, j):
                row = self.P[4*(i//h)+j//h]
                return sum(t*M(i % h, j % h) for t, M in zip(row, saved, strict=True)) % self.p
            return a.store(out, d, d, post)

    def grid(self, a, d, x, k, y, A, C, out, z):
        nx, nk, ny = ((s+d-1)//d for s in (x, k, y))
        n, w = nx*nk*ny, d*d
        temp = z+n*w
        assert temp+2*w == a.base+a.top
        before = a.cols, a.moves
        tiles = []
        for i, j, l in product(range(nx), range(nk), range(ny)):
            X = a.store(temp, d, d, lambda r, s:
                        A(i*d+r, j*d+s) if i*d+r < x and j*d+s < k else 0)
            Y = a.store(temp+w, d, d, lambda r, s:
                        C(j*d+r, l*d+s) if j*d+r < k and l*d+s < y else 0)
            index = (i*nk+j)*ny+l
            assert index == len(tiles)
            tiles.append(self.crop(a, d, X, Y, z+index*w))
            a.cols += w*self.add
            a.moves += 7*w

        def entry(i, j):
            return sum(tiles[(i//d*nk+l)*ny+j//d](i % d, j % d) for l in range(nk)) % self.q

        u = a.store(out, x, y, entry)
        cols, moves = tile_cost(self.B, d)
        assert (a.cols-before[0], a.moves-before[1]) == (n*cols, n*moves)
        assert all(u(i, j) == sum(A(i, l)*C(l, j) for l in range(k)) % self.q
                   for i, j in product(range(x), range(y)))
        self.stats.update(grids=1, tiles=n, partial=any(t % d for t in (x, k, y)), multi=nk > 1)
        return u

    def quadrant(self, a, d, A, out):
        if d == 1:
            return super().quadrant(a, d, A, out)
        h, q = d//2, self.q
        with a.frame(31*d*d) as base:
            cursor = base

            def slot(n):
                nonlocal cursor
                dest = cursor
                cursor += n*n
                assert cursor <= a.base+a.top
                return dest

            def mul(X, Y):
                return self.crop(a, d, X, Y, slot(d))

            def combine(X, Y, sign=-1):
                a.cols += d*d*(self.mul+self.add)
                a.moves += 6*d*d
                return a.store(slot(d), d, d, lambda i, j: (X(i, j)+sign*Y(i, j)) % q)

            pending = []
            for u, v in product((0, h), repeat=2):
                child = self.quadrant(a, h, lambda i, j: A(u+i, v+j), slot(h))

                def X(i, j, u=u, v=v, child=child):
                    return child(i-v, j-u) if v <= i < v+h and u <= j < u+h else 0

                if (u, v) != (h, h):
                    pending.append((A, X))
                    A = combine(A, mul(mul(A, X), A))

            def eye(i, j):
                return int(i == j)
            for A, V in reversed(pending):
                L = combine(eye, mul(V, A))
                R = combine(eye, mul(A, V))
                X = combine(V, mul(mul(L, X), R), 1)
            assert cursor == a.base+a.top
            self.stats.update(pivots=1, copy_words=d*d)
            return a.store(out, d, d, X)

    def place(self, a, x, ids, tape, out, alpha=0):
        s, q = len(ids), self.q
        d = 1 << c(s)
        size, steps, cols, moves, frame = dimensions(self.B, x, s)
        before = a.data[:a.base]
        rights = a.data[a.base+size:]
        orig = a.cols, a.moves, a.steps, a.bill
        assert out+x*s <= a.base
        with a.frame(frame) as base:
            X = a.store(base, x, s, lambda i, j: tape[out+i*s+j] % q)
            assert frame+inverse(self.B, d)[0] <= size
            U = self.quadrant(a, d, lambda i, j: X(ids[i], j) if max(i, j) < s else 0,
                              base+2*x*s)
            det, ref = invert([[X(i, j) for j in range(s)] for i in ids], q)
            assert det and all(U(i, j) == ref[i][j] for i, j in product(range(s), repeat=2))
            if s:
                self.grid(a, s, x, s, s, X, U, out, base+2*x*s+d*d)
        assert a.top == 0 and a.data[a.base+size:] == rights
        assert a.data[:out] == before[:out] and a.data[out+x*s:a.base] == before[out+x*s:]
        assert (a.cols-orig[0], a.moves-orig[1]) == (cols, moves)
        assert a.steps-orig[2] == steps
        assert a.bill-orig[3] == steps//2*(3*a.L+5)
        w = 4*a.L+8
        alpha = max(alpha, c(c(self.n)*self.n*self.n+2+256*self.n*self.n))
        assert a.base+a.cap < 1 << alpha
        factor = 1+5*(1+(alpha+w+self.B)//(self.B+1))
        growth = 12**(c(s)//2)
        rate = 4*(8*self.B+148000)*growth
        assert cols+moves*(self.B+alpha+1)+steps*w <= (
            2*w+((2*self.B+1)+x*rate)*(self.mul+self.add)*factor)
        self.stats.update(slices=1, empty=not s, frames=steps//2, checked=steps//2*(3*a.L+5))


def check_pass(graph, order, tensor, stats):
    (directory, tape, L), refs = write(graph, order, 12, stats)
    n = len(order)
    r = max((len(row[3]) for row in directory), default=0)
    cap = max((dimensions(1, len(src), len(ids))[0]
               for src, _, _, ids, _ in directory), default=0)
    assert len(tape)+cap <= c(n)*n*r+1+256*n*r
    assert len(tape)+cap < 1 << c(c(n)*n*n+2+256*n*n)
    a = Ram(c(2+256*n*n), len(tape), cap)
    for q in (2, 3, 7, 101):
        if any(row[2] % q == 0 for row in directory):
            stats['excluded'] += 1
            continue
        engine = Engine(n, q, 7, tensor, stats)
        a.trace.clear()
        for src, _, _, ids, code in directory:
            engine.place(a, len(src), ids, tape, code % (1 << L))
        assert a.high == cap
        # Read only after the last projection, with all scratch poisoned.
        a.data[a.base:a.base+a.cap] = [-1]*a.cap
        for (src, _, D, ids, code), ref in zip(directory, refs, strict=True):
            offset, width = code % (1 << L), len(ids)
            for i, j in product(range(len(src)), range(width)):
                assert a.data[offset+i*width+j]*D % q == ref[3][1][i][j] % q
                stats['retained'] += 1
        stats.update(passes=1, binary=q == 2)


def check_dispatch(stats):
    """Exercise dispatch_spec with exact fits, dirty slots and zero-area jobs."""
    for d, n, z, space, pad in product(range(6), (*range(1, 7), 48), (0, 11), (0, 1, 37), (0, 5)):
        area = d*d
        left = z+n*area
        right = z+(n+1)*area
        scratch = z+(n+2)*area
        top = scratch+space
        mem = list(range(top+pad))
        for i in range(n):
            old = mem.copy()
            out = z+i*area
            assert z <= out <= out+area <= left <= left+area == right
            assert right+area == scratch <= top <= len(mem)
            # The second reader must still observe the original prefix.
            mem[left:right] = [sum(mem[:z])+i+j for j in range(area)]
            mem[right:scratch] = [sum(mem[:z])+2*i+j for j in range(area)]
            mem[scratch:top] = [-1]*space
            mem[out:out+area] = [mem[left+j]+mem[right+j] for j in range(area)]
            assert mem[out:out+area] == [2*sum(old[:z])+3*i+2*j for j in range(area)]
            assert len(mem) == len(old) and mem[:out] == old[:out] and mem[top:] == old[top:]
            assert mem[out+area:left] == old[out+area:left]
            stats.update(dispatches=1, zero_area=d == 0)


def main():
    stats, tensor, rng = Counter(), coefficients(), Random(18243)
    check_dispatch(stats)
    for L in range(7):
        for x, n in product(range(1 << L), repeat=2):
            assert pop(L, x, n) == ((x-n, L+2) if n <= x else None)
            stats['pop'] += 1
            for cap in range(1 << L):
                assert push(L, cap, x, n) == ((x+n, 2*L+3) if x+n <= cap else None)
                stats['push'] += 1
    a = Ram(4, 1, 2)
    old = a.store(0, 1, 1, lambda i, j: 0)
    a.store(0, 1, 1, lambda i, j: 0)
    for action in (lambda: old(0, 0), lambda: a.store(1, 1, 1, old)):
        try:
            action()
        except AssertionError:
            stats['rejected'] += 1
    assert stats['rejected'] == 2
    for q in (2, 3, 11):
        engine = Engine(16, q, 4, tensor, stats)
        for d in range(1, 6):
            for x, k, y in ((0, d, d), (d, 0, d), (d+1, d+1, d+1), (d, d, 0)):
                A = [[rng.randrange(q) for _ in range(k)] for _ in range(x)]
                C = [[rng.randrange(q) for _ in range(y)] for _ in range(k)]
                tiles = ((x+d-1)//d)*((k+d-1)//d)*((y+d-1)//d)
                frame = (tiles+2)*d*d
                a = Ram(18, x*y+7, frame+square(d)[0])
                with a.frame(frame) as z:
                    engine.grid(a, d, x, k, y, lambda i, j: A[i][j], lambda i, j: C[i][j], 2, z)
                assert a.top == 0
    for n in range(10):
        for den in (0, 2, 4):
            graph = [[] for _ in range(n)]
            for i, j in product(range(n), repeat=2):
                if i < j and rng.randrange(4) < den:
                    graph[i].append(j)
                    graph[j].append(i)
            check_pass(graph, rng.sample(range(n), n), tensor, stats)
    assert stats['multi'] and stats['excluded'] and stats['binary'] and stats['retained']
    assert stats['scalar_products'] == stats['crops']+47*stats['tensor_nodes']
    print('ram', stats)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
