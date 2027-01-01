"""Check StoredBank.rows from sorted support rows with python3 -B.

The scan keeps only the two dirty banks and the generated address vectors
between packets. The field reference and final image check are uncharged.
"""
from collections import Counter
from itertools import product
from random import Random

from check_cut_hit_bank import Banks
from check_cut_pivot import depth, scan
from check_cut_stream import checked


class Coupled(Banks):
    def walk(self, d, base, stride):
        offsets, cursor = [], base
        for _ in range(d):
            offsets.append(cursor)
            cursor = self.advance(cursor, stride)
        assert offsets == [base+i*stride for i in range(d)]
        return offsets

    def probe(self, offsets, hits):
        d, b = len(offsets), self.word.b
        base, end, count = self.c, self.k, 0
        before = self.buf[:]
        for i in range(d):
            self.cost += 1
            if i in hits:
                self.put(self.buf, end, self.A, base)
                end = self.advance(end, self.A)
                count = self.advance(count, 1)
            base = self.advance(base, d*b)
        assert count == len(hits)
        assert before[:self.k] == self.buf[:self.k] and before[end:] == self.buf[end:]
        self.stats['shorter'] += count < self.previous
        self.previous = count

        sample = []
        for off in offsets:
            at, words = self.k, []
            for _ in range(count):
                col = self.get(self.buf, at, self.A)
                words.append(self.get(self.mat, self.advance(col, off), b))
                at = self.advance(at, self.A)
            assert at == end
            value = 0
            for x in reversed(words):
                value = self.word.plus(x, value)
            sample.append(value)
        return sample

    def pivot(self, offsets, bases, v, i):
        w = self.word
        matrix = [[self.get(self.mat, self.advance(base, off), w.b) for base in bases]
                  for off in offsets]
        self.stats.update(reloads=1, reloaded_words=len(matrix)**2)
        inv = w.reciprocal(v[i])
        norm = [w.times(x, inv) for x in matrix[i]]
        self.refresh([[w.minus(x, w.times(t, u)) for x, u in zip(row, norm, strict=True)]
                      for row, t in zip(matrix, v, strict=True)])
        return norm

    def batch(self, n, rows):
        d, w, A = len(rows), self.word, self.A
        start = self.cost+w.columns+self.stats['id_columns']
        offsets = self.walk(d, 0, w.b)
        bases = self.walk(d, self.c, d*w.b)
        self.refresh([[int(i == j) for j in range(d)] for i in range(d)])
        self.previous = 0
        tape = []
        for j, hits in checked(n, list(map(sorted, rows)), self.stats):
            v = self.probe(offsets, set(hits))
            i = next((i for i, x in enumerate(v) if not w.zero(x)), None)
            if i is not None:
                tape.append((i, j, self.pivot(offsets, bases, v, i)))
        measured = self.cost+w.columns+self.stats['id_columns']-start
        expected, fee = scan(rows, w.q, Counter())
        assert tape == expected
        self.check_image(rows, expected)

        # Derive all counts independently from the input and field transcript.
        active = set().union(*rows)
        mass, a, t = sum(map(len, rows)), len(active), len(expected)
        comparisons = sum(2*sum(bool(row) and max(row) >= j for row in rows)-1
                          for j in active)
        tests = sum(i+1 for i, _, _ in expected)+(a-t)*d
        image = d*(d*self.cell+A)
        update = (2*w.b+d)*w.mul+d*d*(w.mul+w.add)
        exact = ((comparisons+mass)*depth(n)+2*d*A+image
                 + a*d*(A+1)+mass*(self.push+d*self.read)+tests*w.b
                 + t*(d*d*self.cell+update+image))
        rate = A+1+self.push+self.read+w.b+self.cell+w.rate+self.cell+A+2*A
        assert measured == exact <= fee*(depth(n)+rate)
        assert fee <= 3*d*mass+4*d**3
        self.stats.update(batches=1, empty=d == 0, pivots=t, misses=a-t,
                          tests=tests, skipped=d*a-tests, charge=measured,
                          reserve=fee*(depth(n)+rate))
        return tape

    def check_image(self, rows, steps):
        d, b, q = len(rows), self.word.b, self.word.q
        ref = [[int(i == j) for j in range(d)] for i in range(d)]
        for _, j, norm in steps:
            for line in ref:
                v = sum(x for x, row in zip(line, rows, strict=True) if j in row)
                line[:] = [(x-v*u) % q for x, u in zip(line, norm, strict=True)]
        bits = bytearray(ref[i][j] >> k & 1 for j in range(d)
                         for i in range(d) for k in range(b))
        assert self.mat[self.c:self.c+len(bits)] == bits


def main():
    stats = Counter()
    for d, n, q in product(range(4), range(4), (2, 3, 5)):
        banks = Coupled(q, depth(q), 0, 0, d, 0, stats)
        for mask in range(1 << (d*n)):
            banks.batch(n, [{j for j in range(n) if mask >> (i*n+j) & 1}
                            for i in range(d)])
    rng = Random(182102)
    for q, slack in product((2, 7, 17, 31), (0, 2)):
        banks = Coupled(q, depth(q)+slack, 3, 5, 9, 7, stats)
        for d, n in zip((9, 3, 6, 0, 7, 1, 4), (17, 31, 16, 0, 15, 1, 32), strict=True):
            banks.batch(n, [{j for j in range(n) if rng.randrange(4) == 0}
                            for _ in range(d)])
    assert stats['images'] == stats['batches']+stats['reloads']
    assert stats['pivots'] == stats['reloads']
    assert all(stats[k] for k in ('empty', 'shorter', 'misses', 'skipped', 'carries'))
    print(' '.join(f'{k}={stats[k]}' for k in sorted(stats)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
