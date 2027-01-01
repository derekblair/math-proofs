"""Run check_packed_components through bounded ripple-adder cursors.

Use python3 -B with assertions. The reference inspections intentionally
retain direct indexing. The measured accesses use absolute addresses.
"""
from collections import Counter
from random import Random
from unittest.mock import patch

import check_packed_components as packed
from check_direct import adc
from check_peel import hosts


def address(a, x):
    return x if x < 1 << a else None


def add(a, x, y):
    z = adc(a, x or 0, y or 0)
    return address(a, z) if x is not None and y is not None else None


def seek(a, k, w, h, i):
    assert 0 <= i < 1 << h
    x = 0
    for j in reversed(range(h)):
        x = add(a, x, x)
        x = add(a, x, address(a, w) if i >> j & 1 else 0)
    return add(a, address(a, k), x)


def check(raw, rng, totals):
    n = len(raw)
    h = n.bit_length()
    room = n*(5*(n*(n-1)**2).bit_length()+1)
    limit = room+n*(6*h+2)
    a = h+(5*3*h+1+6*h+2).bit_length()
    assert limit < 1 << a
    fields = columns = 0

    class Addressed(packed.Column):
        def cursor(self, i):
            nonlocal fields, columns
            assert 0 <= i < n and self.width >= h > 0
            c = seek(a, room+self.start, self.width, h, i)
            fields += 1
            columns += (2*h+1)*a
            for _ in range(self.width):
                assert room <= c < limit
                yield c-room
                self.probes += 1
                c = add(a, c, 1)
                columns += a
            assert c == room+self.start+(i+1)*self.width <= limit

        def read(self, i):
            v = sum(self.data[j] << b for b, j in enumerate(self.cursor(i)))
            assert v == self.inspect(i)
            return v

        def write(self, i, value):
            assert 0 <= value < 1 << self.width
            for b, j in enumerate(self.cursor(i)):
                self.data[j] = value >> b & 1
            assert self.inspect(i) == value

    stats = Counter()
    with patch.object(packed, 'Column', Addressed):
        packed.check(raw, rng, stats)
    probes = stats['scan_probes']+stats['scatter_probes']+stats['test_probes']
    assert fields == stats['scan_probes']//max(h, 1)+8*n+3*n*(h+1)
    assert columns == ((2*h+1)*fields+probes)*a
    base = n+1+sum(map(len, raw))
    rate = (4*h+2*h+10*h+2*h*h)+(h+6*h)+(h+3*(3*h+2))+(h+1)*(6*h+2)
    assert columns <= probes*(4*a) <= base*rate*(4*a)
    totals.update(inputs=1, fields=fields, probes=probes, columns=columns,
                  allowance=probes*4*a, trials=stats['thresholds'])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    guard = Counter()
    for a in range(6):
        for k in range((1 << a)+2):
            for w in range((1 << a)+2):
                for i in range(16):
                    z = seek(a, k, w, 4, i)
                    assert z == address(a, k+i*w)
                    guard.update(tests=1, overflows=z is None)
    print('seek', dict(guard))
    rng = Random(182900)
    totals = Counter()
    for limit, symmetric in ((4, False), (5, True)):
        for graph in hosts(limit, symmetric, rng):
            check(graph, rng, totals)
    print('small', dict(totals))
    for k in range(1, 9):
        n = 1 << k
        graph = [[x-(1 << j) for j in range(k) if (x+1) % (2 << j) == 0] for x in range(n)]
        check(graph, rng, totals)
    for m in range(3, 36):
        graph = [[y for y in range(m) if x % 3 != y % 3] for x in range(m)]
        graph.extend([x+1]*rng.randint(1, 5) for x in range(m, 2*m-1))
        check(graph+[[]], rng, totals)
    print('all', dict(totals))
