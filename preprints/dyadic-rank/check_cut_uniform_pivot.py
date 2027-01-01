"""From interleaved input to thin directed factors on an addressed heap.

No precomputed panels. Sort by the supplied order, scan only active columns
and replay a transcript on each original row. Run with python3 -B.
"""
from collections import Counter
from random import Random

from check_cut_bank_acquire import Meter, encode
from check_cut_uniform_square import Heap


def sort(m, a, size):
    """Bottom-up merge. May return either buffer."""
    if size < 2:
        return a
    b, step = m.reserve(size), 1
    while step < size:
        for lo in range(0, size, 2*step):
            mid, hi = min(size, lo+step), min(size, lo+2*step)
            i, j = lo, mid
            for pos in range(lo, hi):
                if j == hi or (i != mid and m[a+i] <= m[a+j]):
                    m[b+pos] = m[a+i]
                    i += 1
                else:
                    m[b+pos] = m[a+j]
                    j += 1
        step *= 2
        a, b = b, a
    return a


class Graph:
    def __init__(self, m, n, p, limit, src):
        self.m, self.n = m, n
        self.meter = Meter()
        self.src, self.h = src, limit.bit_length()+1
        self.b = max(len(src), p+2, self.h).bit_length()
        w = n.bit_length()
        begin = (p+2)*n*self.h
        k, rem = divmod(len(src)-begin, max(1, 2*w))
        assert k >= n and not rem
        e = self.e = k-n
        self.order, inv = m.reserve(n), m.reserve(n)
        edges = m.reserve(e)
        ni = ne = 0
        for j in range(k):
            x = self.meter.word(self.b, src, begin+2*w*j, w)
            y = self.meter.word(self.b, src, begin+2*w*j+w, w)
            assert x <= n and y < n and x != y
            if x == n:
                assert ni < n and not m[inv+y]
                m[self.order+ni] = y
                ni += 1
                m[inv+y] = ni
            else:
                assert ne < e
                m[edges+ne] = n*x+y
                ne += 1
        assert ni == n and ne == e
        for i in range(e):
            x, y = divmod(m[edges+i], n)
            m[edges+i] = n*(m[inv+x]-1)+m[inv+y]-1
        edges = sort(m, edges, e)
        self.offset = m.reserve(n+1)
        pos = 0
        for x in range(n):
            m[self.offset+x] = m.top
            while pos < e and m[edges+pos]//n == x:
                if not pos or m[edges+pos-1] != m[edges+pos]:
                    m.push(m[edges+pos] % n)
                pos += 1
        m[self.offset+n] = m.top
        assert pos == e

    def weight(self, i):
        z = self.meter.word(self.b, self.src, self.h*i, self.h)
        return -(z >> 1) if z & 1 else z >> 1

    def row(self, x):
        for j in range(self.m[self.offset+x], self.m[self.offset+x+1]):
            yield self.m[j]

    def hit(self, x, y):
        m = self.m
        lo, hi = m[self.offset+x], m[self.offset+x+1]
        while lo < hi:
            j = (lo+hi)//2
            y0 = m[j]
            if y == y0:
                return 1
            if y0 < y:
                lo = j+1
            else:
                hi = j
        return 0


def batch(g, pool, d, t, q, stats):
    m, base = g.m, g.m.top
    for i in range(d):
        for j in g.row(m[pool+i]):
            stats['scanned'] += 1
            if j in t:
                m.push(j*d+i)
    size = m.top-base
    keys = sort(m, base, size)
    mat, v = m.reserve(d*d), m.reserve(d)
    for i in range(d):
        m[mat+i*d+i] = 1
    ids, records = m.reserve(d), m.reserve(d*(1+d))
    pos = rank = 0
    while pos < size:
        j = m[keys+pos]//d
        for x in range(d):
            m[v+x] = 0
        while pos < size and m[keys+pos]//d == j:
            i = m[keys+pos] % d
            for x in range(d):
                m[v+x] = (m[v+x]+m[mat+x*d+i]) % q
            pos += 1
        for i in range(d):
            if not m[v+i]:
                continue
            m[ids+rank] = m[pool+i]
            u = records+rank*(d+1)
            m[u] = j
            inv = pow(m[v+i], q-2, q)
            for y in range(d):
                m[u+1+y] = m[mat+i*d+y]*inv % q
            for x in range(d):
                for y in range(d):
                    cell = mat+x*d+y
                    m[cell] = (m[cell]-m[v+x]*m[u+1+y]) % q
            rank += 1
            break
    assert rank <= d
    stats.update(batches=1, hits=size, pivots=rank, candidates=d, entries=d*d)
    return ids, rank, records


def factor(g, s, t, q, stats):
    m = g.m

    def select(lo, hi):
        if hi == lo+1:
            pool, d = m.push(lo), 1
        else:
            mid = (lo+hi)//2
            l, a = select(lo, mid)
            r, b = select(mid, hi)
            pool, d = m.top, a+b
            for off, count in ((l, a), (r, b)):
                for i in range(count):
                    m.push(m[off+i])
        return batch(g, pool, d, t, q, stats)[:2]

    assert s and t
    ids, d = select(s.start, s.stop)
    _, k, transcript = batch(g, ids, d, t, q, stats)
    assert d == k
    A, B = m.reserve(len(s)*d), m.reserve(len(t)*d)
    for x in s:
        c = A+(x-s.start)*d
        for j in range(d):
            u = transcript+j*(1+d)
            y = m[u]
            delta = g.hit(x, y)
            for i in range(d):
                delta = (delta-m[c+i]*g.hit(m[ids+i], y)) % q
            for i in range(d):
                m[c+i] = (m[c+i]+delta*m[u+1+i]) % q
    for y in t:
        for a in range(d):
            m[B+(y-t.start)*d+a] = g.hit(m[ids+a], y)
    stats.update(cuts=1, replay=len(s)*d, zero=not d)
    stats['rank'] = max(stats['rank'], d)
    return d, A, B


def check():
    from check_cut_pivot import rank
    rng, stats = Random(182580), Counter()
    for n in range(2, 20):
        for trial in range(12+(n == 8)):
            raw = [[y for y in range(n) if x != y and rng.randrange(12) < trial] for x in range(n)]
            order = rng.sample(range(n), n)
            pairs = [(x, y) for x, row in enumerate(raw) for y in row for _ in range(rng.randrange(1, 4))]
            rng.shuffle(pairs)
            for x in order:
                pairs.insert(rng.randrange(len(pairs)+1), (n, x))
            order = [x for i, x in pairs if i == n]
            if trial == 12:
                # J_4-I_4 has rank four over Q and three in characteristic three.
                order = list(range(8))
                raw = [[y for y in order if y % 4 != x % 4] for x in order]
                pairs = [(n, x) for x in order]+[(x, y) for x in order for y in raw[x]]
            src = encode(n, 2, [0]*(5*n), pairs)
            m = Heap()
            g = Graph(m, n, 3, 2, src)
            assert [m[g.order+i] for i in range(n)] == order
            for x in range(n):
                assert list(g.row(x)) == [j for j in range(n) if order[j] in raw[order[x]]]
            k = 4 if trial == 12 else rng.randrange(1, n)
            for s, t in ((range(k), range(k, n)), (range(k, n), range(k))):
                rows, cols = [raw[order[x]] for x in s], [order[y] for y in t]
                rational = rank(rows, cols)
                for q in (3, 5, 17):
                    before = m.top
                    d, A, B = factor(g, s, t, q, stats)
                    assert d == rank(rows, cols, q) <= rational
                    for i, row in enumerate(rows):
                        for j, y in enumerate(cols):
                            assert sum(m[A+i*d+a]*m[B+j*d+a] for a in range(d)) % q == (y in row)
                    stats.update(entries_checked=len(s)*len(t), drops=d < rational, words=m.top-before)
    assert stats['drops'] >= 2
    print('pivots', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check()
