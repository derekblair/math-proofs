"""Interleaved file to packed, duplicate-free rows. Run python3 -B.

Count individual source bits and packed data accesses separately from
control. The walk compiler checks the permutation and uses original IDs.
"""
from collections import Counter
from itertools import product

from check_cut_bank_acquire import encode
from check_cut_bit_packed import Packed


def reserve(width, size):
    """Uninitialized span. Charge writes only when the caller sets a word."""
    m = Packed(width)
    assert size*width < 1 << width
    m.end = size
    m.data = bytearray([0xa5])*((size*width+7)//8)
    return m


class Rows:
    def __init__(self, n, p, limit, src, width):
        self.n, self.p, self.limit = n, p, limit
        self.src, self.bits = src, 0
        self.h = limit.bit_length()+1
        w = n.bit_length()
        length = len(src)-(p+2)*n*self.h
        assert length >= 0
        pairs, rem = divmod(length, max(1, 2*w))
        assert rem == 0 and pairs >= n and (n or not pairs)
        self.e = e = pairs-n
        self.base = base = 3*n+2*e
        self.dst = dst = base+n+1
        self.mem = m = reserve(width, dst+e)
        for j in range(3*n):  # heads, permutation flags, last row stamps
            m[j] = 0
        k = orders = 0
        pos = len(src)-length
        while pos < len(src):
            x, y = self.read(pos, w), self.read(pos+w, w)
            pos += 2*w
            assert x <= n and y < n and x != y
            if x == n:
                assert m[n+y] == 0
                m[n+y] = 1
                orders += 1
            else:
                assert k < e
                i = 3*n+2*k
                m[i], m[i+1] = y, m[x]
                k += 1  # one-based occurrence numbers with zero denoting null
                m[x] = k
        assert k == e and orders == n
        d = 0
        for x in range(n):
            m[base+x] = d
            j = m[x]
            while j:
                i = 3*n+2*(j-1)
                y, j = m[i], m[i+1]
                if m[2*n+y] != x+1:
                    m[2*n+y] = x+1
                    m[dst+d] = y
                    d += 1
        m[base+n] = d
        self.d = d
        assert self.bits == 2*w*(n+e)
        assert m.reads == (2*n+4*e)*width
        assert m.writes == (5*n+3*e+2*d+1)*width

    def read(self, pos, w):
        assert 0 <= pos <= pos+w <= len(self.src)
        x = 0
        for j in reversed(range(w)):
            x = 2*x+self.src[pos+j]
            self.bits += 1
        return x

    def weight(self, j):
        z = self.read(j*self.h, self.h)
        assert z != 1 and z//2 <= self.limit
        return -(z//2) if z & 1 else z//2

    def row(self, x):
        i = self.base+x
        for j in range(self.mem[i], self.mem[i+1]):
            yield self.mem[self.dst+j]

    def survey(self):
        # Include returns. No new marks or records needed for this pass.
        m = self.mem
        before = m.reads
        total = 0
        for j in range(self.d):
            i = self.base+m[self.dst+j]
            total += m[i+1]-m[i]
        assert m.reads-before == 3*self.d*m.width
        return total


def test(n, pairs, totals):
    z = [j%5-2 for j in range(5*n)]
    file = encode(n, 2, z, pairs)
    rows = Rows(n, 3, 2, file, 17)
    assert [rows.weight(i) for i in range(len(z))] == z and rows.bits == len(file)
    edges = {(x, y) for x, y in pairs if x < n}
    assert rows.d == len(edges)
    for x in range(n):
        assert sorted(rows.row(x)) == sorted(v for u, v in edges if u == x)
    walks = sum(y == u for x, y in edges for u, v in edges)
    assert rows.survey() == walks
    totals.update(files=1, occurrences=rows.e, edges=rows.d, walks=walks)


if __name__ == '__main__':
    counts = Counter()
    test(0, [], counts)
    test(1, [(1, 0)], counts)
    for n in (2, 3):
        arcs = [(x, y) for x in range(n) for y in range(n) if x != y]
        for k in range(5):
            for seq in product(arcs, repeat=k):
                pairs = list(seq)
                for j in range(n):
                    pairs.insert((j*3+k) % (len(pairs)+1), (n, j))
                test(n, pairs, counts)
    for bad in ([(2, 0)]*2, [(2, 0), (0, 1)], [(2, 0), (2, 1), (1, 1)],
                [(2, 0), (2, 1), (3, 1)], [(2, 0), (2, 2)]):
        try:
            Rows(2, 3, 2, encode(2, 2, [0]*10, bad), 17)
        except AssertionError:
            counts['rejected'] += 1
        else:
            raise AssertionError(bad)
    print(dict(counts))
