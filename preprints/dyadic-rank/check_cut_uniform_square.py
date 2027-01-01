"""Interleave operand vectors and reverse records on one addressed heap.

Run python3 -B. All mixed terms, including zero coefficients, get records.
The tensor is fixed. Only its digits are read from the earlier implementation.
The bounded runs use 64-bit words. A write initializes each allocated cell.
"""
from array import array
from collections import Counter
from random import Random

from check_tiled import coefficients


class Heap:
    def __init__(self):
        self.a = array('Q', [0])  # null
        self.reads, self.writes, self.top = 0, 1, 1
        assert self.a.itemsize == 8

    def reserve(self, size, fill=0):
        base = self.top
        assert size >= 0 and base+size < 1 << 58
        self.top += size
        self.writes += size
        # The physical high-water mark persists across passes. No free zeros.
        if self.top > len(self.a):
            self.a.extend(array('Q', [0])*(self.top-len(self.a)))
        for i in range(base, self.top):
            self.a[i] = fill
        return base

    def push(self, value):
        i = self.top
        if i == len(self.a):
            self.a.append(value)
        else:
            self.a[i] = value
        self.top += 1
        self.writes += 1
        assert self.top < 1 << 58
        return i

    def __getitem__(self, i):
        assert 0 < i < self.top
        self.reads += 1
        return self.a[i]

    def __setitem__(self, i, v):
        assert 0 < i < self.top
        self.writes += 1
        self.a[i] = v


class Trace:
    def __init__(self, mem, q, tensor):
        self.m, self.q = mem, q
        self.last = self.ops = self.products = 0
        self.zero, self.one = self.leaf(0), self.leaf(1)
        self.tensor = mem.top
        for family, table in enumerate(tensor):
            for row in table:
                for v in row:
                    x = v % q
                    if family == 2:
                        for _ in range(4):
                            x = (x+(x & 1)*q)//2
                    mem.push(x)
        assert mem.top == self.tensor+2304

    def leaf(self, v):
        i = self.m.push(v % self.q)
        self.m.push(0)
        return i

    def gate(self, x, y, c=1):
        # q is reserved for multiplication. Otherwise compute x+c*y.
        m, q = self.m, self.q
        assert 0 <= c <= q and max(x, y)+1 < m.top
        a, b = m[x], m[y]
        m.push(self.last)
        m.push(x)
        m.push(y)
        m.push(c)
        self.last = self.leaf(a*b if c == q else a+c*b)
        self.ops += 1
        self.products += int(c == q)
        return self.last

    def mul(self, x, y):
        return self.gate(x, y, self.q)

    def reverse(self, out):
        m, q, v = self.m, self.q, self.last
        count, before = 0, m.reads+m.writes
        m[out+1] = 1
        while v:
            prev, x, y, c, g = m[v-4], m[v-3], m[v-2], m[v-1], m[v+1]
            assert max(prev, x, y)+1 <= v-4
            dx, dy = (m[y], m[x]) if c == q else (1, c)
            m[x+1] = (m[x+1]+dx*g) % q
            m[y+1] = (m[y+1]+dy*g) % q  # x may equal y
            count += 1
            v = prev
        assert count == self.ops
        assert m.reads+m.writes-before == 1+9*count+2*self.products

    def square(self, a, b, n):
        m = self.m
        if n == 1:
            return m.push(self.mul(m[a], m[b]))
        assert n % 4 == 0
        h = n//4
        out = m.reserve(n*n, self.zero)
        for r in range(48):
            pair = m.reserve(2*h*h)
            for side, base in enumerate((a, b)):
                coeff = self.tensor+768*side+16*r
                for i in range(h):
                    for j in range(h):
                        v = self.zero
                        for k in range(16):
                            u, w = divmod(k, 4)
                            y = m[base+(u*h+i)*n+w*h+j]
                            v = self.gate(v, y, m[coeff+k])
                        m[pair+(side*h+i)*h+j] = v
            z = self.square(pair, pair+h*h, h)
            for k in range(16):
                u, w = divmod(k, 4)
                c = m[self.tensor+1536+k*48+r]
                for i in range(h):
                    for j in range(h):
                        slot = out+(u*h+i)*n+w*h+j
                        m[slot] = self.gate(m[slot], m[z+i*h+j], c)
        return out

    def grid(self, a, b, d, z, e, stats):
        m, depth = self.m, ((d-1).bit_length()+1)//2
        n = 4**depth
        out = m.reserve(d*e, self.zero)
        for start in range(0, z, d):
            for col in range(0, e, d):
                before = m.top
                x = m.reserve(n*n, self.zero)
                y = m.reserve(n*n, self.zero)
                width = min(d, e-col)
                for i in range(d):
                    for k in range(min(d, z-start)):
                        m[x+i*n+k] = m[a+i*z+start+k]
                for k in range(min(d, z-start)):
                    for j in range(width):
                        m[y+k*n+j] = m[b+(start+k)*e+col+j]
                begin, ops = m.top, self.ops
                w = self.square(x, y, n)
                gates = self.ops-ops
                pointers = m.top-begin-6*gates
                assert gates+72*16**depth == 73*48**depth
                assert 2*pointers+7*16**depth == 9*48**depth
                for i in range(d):
                    for j in range(width):
                        pos = out+i*e+col+j
                        m[pos] = self.gate(m[pos], m[w+i*n+j])
                assert m.top-before <= 443*48**depth
                stats.update(tiles=1, tensor_gates=gates, square_pointers=pointers,
                             padded=n > d, fringe=width < d or z-start < d)
        return out


def check():
    rng, stats, tensor = Random(182579), Counter(), coefficients()
    for d, z, e in ((1, 0, 3), (1, 2, 1), (2, 3, 5), (4, 4, 4), (5, 3, 2)):
        for q in (3, 17):
            m = Heap()
            t = Trace(m, q, tensor)
            a, b = m.reserve(d*z), m.reserve(z*e)
            A, B = [rng.randrange(q) for _ in range(d*z)], [rng.randrange(q) for _ in range(z*e)]
            for i, v in enumerate(A+B):
                m[a+i] = t.leaf(v)
            w = t.grid(a, b, d, z, e, stats)
            ans = t.zero
            for i in range(d):
                for j in range(e):
                    v = m[w+i*e+j]
                    assert m[v] == sum(A[i*z+k]*B[k*e+j] for k in range(z)) % q
                    ans = t.gate(ans, v, (i*e+j) % q)
            t.reverse(ans)
            for i in range(d):
                for k in range(z):
                    assert m[m[a+i*z+k]+1] == sum((i*e+j)*B[k*e+j] for j in range(e)) % q
            for k in range(z):
                for j in range(e):
                    assert m[m[b+k*e+j]+1] == sum((i*e+j)*A[i*z+k] for i in range(d)) % q
            stats.update(products=1, outputs=d*e, partials=z*(d+e), words=m.top,
                         reads=m.reads, writes=m.writes, gates=t.ops)
    print('tiles', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check()
