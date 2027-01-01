"""Run with python3 -B. Price only the operations of StoredHit.build.

The two bit banks persist throughout each tree. Compare every batch to the
field scan, then check the reconstructed rectangle, including inactive keys.
"""
from collections import Counter
from itertools import product
from random import Random

from check_bias_readback import adc
from check_cut_pivot import depth, rank, scan
from check_cut_word_pivot import Words


class Banks:
    def __init__(self, q, b, c, k, limit, tail, stats):
        self.word = Words(q, b)
        self.c, self.k = c, k
        self.A = A = 2*((c+k+limit+limit*limit*b).bit_length()+1)
        self.limit = limit
        end, stop = c+limit*limit*b, k+limit*A
        assert max(end, stop) < 1 << A
        self.mat = bytearray((i ^ (i >> 1)) & 1 for i in range(end+tail))
        self.buf = bytearray((1+i) & 1 for i in range(stop+tail))
        self.cost = 0
        self.stats = stats
        self.cell = self.port(b)+A
        self.push = self.port(A)+2*A
        self.read = self.port(A)+self.port(b)+2*A+2*(b+1)
        self.rate = self.cell+A+(A+1)+self.push+self.read
        self.previous = 0

    def port(self, size):
        return size*(2*self.A+1)

    def advance(self, i, step):
        j, columns = adc(self.A, i, step)
        assert j == i+step < 1 << self.A
        self.cost += columns
        return j

    def put(self, bank, i, size, value):
        assert 0 <= value < 1 << size and 0 <= i <= len(bank)-size
        for j in range(size):
            bank[i+j] = value >> j & 1
        self.cost += self.port(size)

    def get(self, bank, i, size):
        assert 0 <= i <= len(bank)-size
        self.cost += self.port(size)
        return sum(bank[i+j] << j for j in range(size))

    def refresh(self, matrix):
        d, b = len(matrix), self.word.b
        base, old = self.c, self.mat[:]
        for y in range(d):
            pos = base
            for x in range(d):
                self.put(self.mat, pos, b, matrix[x][y])
                pos = self.advance(pos, b)
            base = self.advance(base, d*b)
            assert pos == base
        assert self.mat[:self.c] == old[:self.c] and self.mat[base:] == old[base:]
        self.stats['images'] += 1

    def gather(self, rows, j):
        A, d, b = self.A, len(rows), self.word.b
        old = self.buf[:]
        pos, out, h = self.c, self.k, 0
        for row in rows:
            self.cost += 1
            if j in row:
                self.put(self.buf, out, A, pos)
                out = self.advance(out, A)
                h = self.advance(h, 1)
            pos = self.advance(pos, d*b)
        assert self.buf[:self.k] == old[:self.k] and self.buf[out:] == old[out:]
        self.stats.update(columns=1, pointers=h, shorter=h < self.previous)
        self.previous = h
        v = []
        for x in range(d):
            i, cells = self.k, []
            for _ in range(h):
                base = self.get(self.buf, i, A)
                a = self.advance(base, x*b)
                cells.append(self.get(self.mat, a, b))
                i = self.advance(i, A)
            assert i == out
            start, value = self.word.columns, 0
            for z in reversed(cells):
                value = self.word.plus(z, value)
            self.cost += self.word.columns-start
            v.append(value)
        return v, d*(A+1)+h*self.push+d*h*self.read

    def run(self, rows):
        q, d, start = self.word.q, len(rows), self.cost
        assert d <= self.limit
        matrix = [[int(x == y) for y in range(d)] for x in range(d)]
        self.refresh(matrix)
        steps, total = [], 0
        for j in sorted(set().union(*rows)):
            v, fee = self.gather(rows, j)
            total += fee
            assert v == [sum(a for a, row in zip(line, rows, strict=True)
                             if j in row) % q for line in matrix]
            if not any(v):
                self.stats['misses'] += 1
                continue
            i = next(i for i, a in enumerate(v) if a)
            norm = [a*pow(v[i], -1, q) % q for a in matrix[i]]
            steps.append((i, j, norm))
            matrix = [[(a-t*u) % q for a, u in zip(line, norm, strict=True)]
                      for line, t in zip(matrix, v, strict=True)]
            self.refresh(matrix)
        ref, fee = scan(rows, q, Counter())
        assert steps == ref
        total += (len(steps)+1)*d*(d*self.cell+self.A)
        assert self.cost-start == total <= fee*self.rate
        self.stats.update(scans=1, empty=d == 0, pivots=len(steps), charge=total)
        return steps


def factor(rows, cols, q, slack, stats):
    n = len(rows)
    r = max(1, rank(rows, cols, q))
    b = (q-1).bit_length()+slack
    bank = Banks(q, b, 3*slack, 5*slack, 2*r, slack, stats)

    def merge(ids, h):
        if h:
            mid = len(ids)//2
            ids = merge(ids[:mid], h-1)+merge(ids[mid:], h-1)
        steps = bank.run([rows[i] for i in ids])
        return sorted(ids[i] for i, _, _ in steps)

    names = merge(list(range(n)), depth(n))
    right = [rows[i] for i in names]
    tape = bank.run(right)
    assert len(names) == len(tape) == rank(rows, cols, q)
    for row in rows:
        coeff = [0]*len(names)

        def entry(y):
            return sum(t for t, line in zip(coeff, right, strict=True) if y in line) % q

        for _, j, norm in tape:
            delta = int(j in row)-entry(j)
            coeff = [(x+delta*t) % q for x, t in zip(coeff, norm, strict=True)]
        assert all(entry(y) == int(y in row) for y in cols)
    room = 6*r*sum(map(len, rows))+16*r*r*n
    assert bank.cost <= (depth(n)+2)*room*bank.rate
    stats['trees'] += 1


def main():
    stats = Counter()
    for n, m in product(range(4), range(5)):
        for mask in range(1 << (n*m)):
            rows = [{j for j in range(m) if mask >> (i*m+j) & 1} for i in range(n)]
            for q in (2, 3, 5):
                factor(rows, range(m), q, mask % 2, stats)
    rng = Random(182101)
    for n, q, slack in product(range(1, 13), (2, 7, 17, 31), (0, 3)):
        cols = list(range(0, 47, 3))
        rows = [{j for j in cols if rng.randrange(4) == 0} for _ in range(n)]
        factor(rows, cols, q, slack, stats)
    assert all(stats[x] for x in ('empty', 'shorter', 'misses', 'pivots'))
    print(' '.join(f'{x}={stats[x]}' for x in sorted(stats)))


if __name__ == '__main__':
    main()
