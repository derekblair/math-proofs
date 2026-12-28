"""Test the forward-only, stamped outdegree scan. Run with python3 -B.

The metered reader sees only n, the symbol count and the input bits.
The sets and direct inspections below are uncharged test oracles.
"""
from collections import Counter
from random import Random

from check_direct import adc, before
from check_peel import hosts


def encode(n, symbols):
    return tuple(y >> j & 1 for y in symbols for j in range(n.bit_length()))


def scan(n, size, stream, dirty):
    h = n.bit_length()
    a = (size*h).bit_length()
    assert len(stream) == size*h and len(dirty) >= n*h
    stamps = dirty.copy()
    flags = [False]*n
    fee = n*(h+2)
    first, many = None, False

    def add(i, j):
        nonlocal fee
        fee += a
        r = adc(a, i, j)
        assert r < 1 << a
        return r

    def seek(i):
        c = 0
        for j in reversed(range(h)):
            c = add(c, c)
            c = add(c, h if i >> j & 1 else 0)
        c = add(0, c)
        assert c == i*h
        return c

    def field(bank, c, value=None):
        nonlocal fee
        start, result = c, 0
        for j in range(h):
            if value is None:
                result |= bank[c] << j
            else:
                bank[c] = value >> j & 1
            fee += a+2
            c = add(c, 1)
        assert c == start+h
        return result

    def same(x, y):
        nonlocal fee
        lt, gt = before(h, x, y), before(h, y, x)
        fee += 2*h
        return not (lt or gt)

    def inspect(i):
        return sum(stamps[i*h+j] << j for j in range(h))

    def fresh(row):
        assert all(inspect(i) == n or inspect(i) < row for i in range(n))

    for i in range(n):
        field(stamps, seek(i), n)
    fresh(0)
    c = x = count = 0
    prefix = set()
    degrees = []
    for j in range(size):
        assert x < n and c == j*h
        y = field(stream, c)
        c = add(c, h)
        fee += h
        if before(h, y, n):
            old = field(stamps, seek(y))
            assert (old == x) == (y in prefix)
            count = adc(h, count, 0, int(not same(old, x)))
            fee += h
            field(stamps, seek(y), x)
            prefix.add(y)
            assert inspect(y) == x and count == len(prefix) < 1 << h
        else:
            assert all((inspect(i) == x) == (i in prefix) for i in range(n))
            degrees.append(count)
            if same(count, n-1):
                flags[x] = True
                fee += h+2
                if first is None:
                    first = x
                else:
                    many = True
            x += 1
            count = 0
            prefix.clear()
            fresh(x)
    assert x == n and c == len(stream) < 1 << a
    assert stamps[n*h:] == dirty[n*h:]
    return degrees, flags, first, many, fee


def check(raw, rng, stats):
    n = len(raw)
    e = sum(map(len, raw))
    h = n.bit_length()
    a = ((n+e)*h).bit_length()
    stream = encode(n, (y for row in raw for y in [*row, n]))
    dirty = [rng.randrange(2) for _ in range(n*h+7)]
    degrees, flags, first, many, fee = scan(n, n+e, stream, dirty)
    assert degrees == [len(set(row)) for row in raw]
    hits = [i for i, d in enumerate(degrees) if d == n-1]
    assert flags == [i in hits for i in range(n)]
    assert first == next(iter(hits), None) and many == (len(hits) > 1)
    loops = any(x in row for x, row in enumerate(raw))
    if not loops:
        assert hits == [x for x, row in enumerate(raw) if set(row) == set(range(n))-{x}]
    access = h*(a+2)+(2*h+1+h)*a
    symbol = h*(a+2)+h*a+a+h
    assert fee == (n+e)*symbol + e*(2*access+3*h) + 2*n*h + n*access + (n+len(hits))*(h+2)
    stats.update(inputs=1, looped=loops, rows=n, empty=raw.count([]), entries=e,
                 repeats=e-sum(degrees), hits=len(hits), misses=not hits,
                 singletons=len(hits) == 1, multiple=many, fee=fee,
                 exact_power=len(stream) > 0 and len(stream) == 1 << (a-1))


def controls():
    # An out-of-alphabet code can masquerade as a row end on malformed input.
    assert scan(2, 2, encode(2, [3, 2]), [0]*4) == scan(2, 2, encode(2, [2, 2]), [0]*4)
    # A loop can replace a required target while preserving the count.
    assert scan(2, 3, encode(2, [0, 2, 2]), [0]*4)[1] == [True, False]
    # At exactly a power of two, all probe addresses fit one fewer bit
    # but the final increment overflows.
    for b in range(1, 16):
        end = 1 << b
        assert adc(b, end-1, 1) == end and end.bit_length() == b+1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    controls()
    rng = Random(182920)
    totals = Counter()
    for limit, symmetric in ((4, False), (5, True)):
        for graph in hosts(limit, symmetric, rng):
            check(graph, rng, totals)
    print('loopless', dict(totals))
    for n in range(4):
        for mask in range(1 << (n*n)):
            check([[y for y in range(n) if mask >> (n*x+y) & 1] for x in range(n)],
                  rng, totals)
    for n in (1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33):
        check([[] for _ in range(n)], rng, totals)
        check([[y for y in range(n) if y != x] for x in range(n)], rng, totals)
        check([[rng.randrange(n) for _ in range(rng.randrange(2*n+1))] for _ in range(n)],
              rng, totals)
    check([[1]*8, [2]*14336, [0, 1, 3, 4, 5, 6, 7, 8]*1025] + [[] for _ in range(6)],
          rng, totals)
    print('all', dict(totals))
