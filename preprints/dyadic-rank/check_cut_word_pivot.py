"""Run with python3 -B. Count only the full-adder columns of cut pivots.

Compare complete transcripts with the field scan, ranks with dense elimination
and the two banks of numeral formulas with the input to the numbered compiler.
Support sets, order, selection, memory and wiring are outside the column count.
"""
from collections import Counter
from itertools import product
from random import Random

from check_bias_readback import adc
from check_cut_build import numeral, strip
from check_cut_pivot import cuts, depth, rank
from check_cut_pivot import scan as field_scan


class Words:
    def __init__(self, q, b):
        assert 2 <= q <= 1 << b
        self.q, self.b = q, b
        self.base = 1 << (b+1)
        self.add = 2*(b+1)
        self.mul = 4*(b+1)*b
        self.rate = 2*b*self.mul+self.mul+self.add
        self.columns = 0

    def ripple(self, width, x, y, carry=0):
        word, cells = adc(width, x, y, carry)
        self.columns += cells
        return word

    def zero(self, x):
        return self.ripple(self.b, x, (1 << self.b)-1) < 1 << self.b

    def plus(self, x, y):
        s = self.ripple(self.b+1, x, y)
        t = self.ripple(self.b+1, s, self.base-self.q)
        return s if t < self.base else t % self.base

    def minus(self, x, y):
        s = self.ripple(self.b+1, x, self.base-1-y, 1)
        t = self.ripple(self.b+1, s % self.base, self.q)
        return (s if s >= self.base else t) % self.base

    def times(self, x, y):
        z = 0
        for j in reversed(range(self.b)):
            z = self.plus(self.plus(z, z), x if y >> j & 1 else 0)
        return z

    def reciprocal(self, x):
        z = 1
        for j in reversed(range(self.b)):
            z = self.times(self.times(z, z), x if (self.q-2) >> j & 1 else 1)
        assert x*z % self.q == 1
        return z


def scan(rows, w, stats):
    d, start = len(rows), w.columns
    matrix = [[int(x == y) for y in range(d)] for x in range(d)]
    steps = []
    tests = 0
    active = sorted(set().union(*rows))
    for j in active:
        hits = [i for i, row in enumerate(rows) if j in row]
        v = [0]*d
        for k in reversed(hits):
            v = [w.plus(row[k], t) for row, t in zip(matrix, v, strict=True)]
        for i, x in enumerate(v):
            tests += 1
            if not w.zero(x):
                inv = w.reciprocal(x)
                norm = [w.times(a, inv) for a in matrix[i]]
                steps.append((i, j, norm))
                matrix = [[w.minus(a, w.times(t, u)) for a, u in zip(row, norm, strict=True)]
                          for row, t in zip(matrix, v, strict=True)]
                break
    expected, fee = field_scan(rows, w.q, Counter())
    assert steps == expected
    exact = d*sum(map(len, rows))*w.add + tests*w.b
    exact += len(steps)*((2*w.b+d)*w.mul + d*d*(w.mul+w.add))
    assert w.columns-start == exact <= fee*w.rate
    stats.update(scans=1, pivots=len(steps), misses=len(active)-len(steps),
                 tests=tests, skipped=d*len(active)-tests, scan_columns=exact)
    return steps, fee


def replay(row, basis, tape, w):
    c = [0]*len(basis)
    for _, j, norm in tape:
        dot = 0
        for i in reversed(range(len(c))):
            dot = w.plus(w.times(c[i], int(j in basis[i])), dot)
        error = w.minus(int(j in row), dot)
        c = [w.plus(x, w.times(error, y)) for x, y in zip(c, norm, strict=True)]
    return c


def factor(rows, cols, w, stats):
    m, start = len(rows), w.columns
    rational = rank(rows, cols)
    r = max(1, rational)

    def tree(ids, h):
        fee, pool = 0, ids
        if h:
            mid = len(ids)//2
            a, left = tree(ids[:mid], h-1)
            b, right = tree(ids[mid:], h-1)
            pool, fee = a+b, left+right
        steps, cost = scan([rows[i] for i in pool], w, stats)
        keep = sorted(pool[i] for i, _, _ in steps)
        assert len(keep) == rank([rows[i] for i in ids], cols, w.q) <= rational
        return keep, fee+cost

    ids, bill = tree(list(range(m)), depth(m))
    basis = [rows[i] for i in ids]
    k = len(ids)
    tape, last = scan(basis, w, stats)
    assert len(tape) == k
    before = w.columns
    left = [replay(row, basis, tape, w) for row in rows]
    exact = m*len(tape)*(2*k*(w.mul+w.add)+w.add)
    replay_fee = m*(k+len(tape)*(5*k+2))
    assert w.columns-before == exact <= replay_fee*w.rate
    for row, c in zip(rows, left, strict=True):
        assert all(0 <= x < w.q for x in c)
        for y in cols:
            assert sum(x for x, b in zip(c, basis, strict=True) if y in b) % w.q == int(y in row)
    total = bill+last+replay_fee
    room = 6*r*sum(map(len, rows))+16*r*r*m
    assert w.columns-start <= total*w.rate
    assert total <= (depth(m)+2)*room + m*8*r*r
    stats.update(blocks=1, empty=k == 0, drops=k < rational, replay_columns=exact,
                 columns=w.columns-start, reserve=total*w.rate, entries=m*len(cols),
                 nonbinary=sum(x > 1 for c in left for x in c))
    return rational, left, basis, total+(m+len(cols))*k


def host(raw, order, w, stats):
    adj = list(map(set, raw))
    n, h, r, fees = len(raw), depth(len(raw)), 1, 0
    for s, t in cuts(order, h):
        rows = [adj[x].intersection(t) for x in sorted(s)]
        a, left, basis, fee = factor(rows, t, w, stats)
        r, fees = max(r, a), fees+fee
        formulas = [({x: numeral(w.b, c[i]) for x, c in zip(sorted(s), left, strict=True)},
                     {y: numeral(w.b, int(y in row)) for y in t})
                    for i, row in enumerate(basis)]
        assert (a, formulas) == strip(adj, s, t, w.q, w.b, Counter())
    quota = sum(map(len, raw))*r+(n+1)*r*r
    assert w.columns <= fees*w.rate <= quota*(6*(h+2)+(16*(h+2)+10)*h)*w.rate
    stats.update(hosts=1, slack=w.b > depth(w.q))


def main():
    small = Counter()
    for m, n in product(range(4), repeat=2):
        for bits in range(1 << (m*n)):
            rows = [{y for y in range(n) if bits >> (i*n+y) & 1} for i in range(m)]
            for q in (2, 3, 5):
                factor(rows, range(n), Words(q, depth(q)), small)
    print("Binary rectangles through 3 by 3 over 2, 3 and 5", dict(small), flush=True)

    rng, runs = Random(182100), Counter()
    for n in (0, 1, 2, 3, 5, 8, 11, 14):
        raw = [[j for j in range(n) if j != i and rng.randrange(5) < 2] for i in range(n)]
        for row in raw:
            row.extend(row[::3])
            rng.shuffle(row)
        order = rng.sample(range(n), n)
        for q in (2, 3, 5, 17, 257):
            host(raw, order, Words(q, depth(q)+n % 3), runs)
    for q in (2, 3, 5, 7):
        # A root block J-I of size q+1 loses rank in characteristic q.
        n = 2*(q+1)
        raw = [[j for j in range(n) if j % (q+1) != i % (q+1)] for i in range(n)]
        before = runs['drops']
        host(raw, list(range(n)), Words(q, depth(q)), runs)
        assert runs['drops'] >= before+2
    for stats in (small, runs):
        assert stats['columns'] == stats['scan_columns']+stats['replay_columns']
        assert all(stats[key] > 0 for key in ('drops', 'empty', 'misses', 'nonbinary', 'skipped'))
    print("Directed cuts with repeated entries and varying field widths", dict(runs))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
