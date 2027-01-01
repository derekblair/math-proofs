"""Run with python3 -B. Read, install, link, stage, play and recover in one slab.

The supplied lengths fit one small destructive pair fixture. The acquired
order determines the doubled host's anchor. Pair enumeration on that host
is independent of the rank-48 compiler. Its generator, the collision
workspace, input and packet banks and comparison oracles are external.
The cache and a one-call buffer both occupy the future playback span.
"""
from collections import Counter
from copy import copy
from functools import lru_cache
from math import factorial
from random import Random
from unittest.mock import patch

import check_cut_bank_reserve as reserve
from check_cut_bank_acquire import Meter, encode, packet_size, read
from check_cut_bank_choices import DOWN, UP, machine
from check_cut_bank_moment import records
from check_cut_bank_sink import unit
from check_cut_bank_transit import relocate
from check_cut_bank_translate import Slab, play
from check_cut_link import compile_caller
from check_cut_odd import screen
from check_cut_padding import independent, padded
from check_cut_pivot import cuts, depth, rank
from check_cut_quotient import reference
from check_cut_records import dirty
from check_cut_source import encode as pack


class Shared(Slab):
    def __init__(self, widths, rng):
        self.data = dirty(rng, sum(widths)+13)
        self.a = len(self.data).bit_length()
        self.stats, self.count, self.charge = Counter(), Counter(), 0

    def install(self, widths):
        tail = self.data[sum(widths):]
        self.spans, fee, status = reserve.install(self.data, 0, widths)
        assert status == 'ok' and self.data[sum(widths):] == tail
        assert not any(self.data[:sum(widths)])
        assert fee == 8*(4*self.a+7)+self.a+3+2*self.a+sum(widths)*(3*self.a+3)+1
        return fee

    def counter(self):
        # A distinct meter for each word width. No new backing allocation.
        other = copy(self)
        other.stats, other.count, other.charge = Counter(), Counter(), 0
        assert other.data is self.data and other.spans is self.spans
        return other


class Region:
    def __init__(self, slab, width, start, limit):
        self.slab, self.width, self.limit = slab.counter(), width, limit
        self.base = (start+width-1)//width
        self.n = 0
        self.stop = (self.base+limit)*width
        lo, hi = slab.spans[6]
        assert start <= self.base*width and lo+self.stop <= hi

    def push(self, word):
        assert self.n < self.limit
        self.slab.word(6, self.base+self.n, self.width, word)
        self.n += 1

    def read(self, i):
        assert 0 <= i < self.n
        return self.slab.word(6, self.base+i, self.width)

    def audit(self, reads, writes):
        self.slab.audit({6: (reads, writes)}, {6: self.width})


def cache_body(ext, p, s, slab):
    # Exercise a live carry out of the six-bit local namespace and
    # destructively overwrite a private input, as in the symbolic fixture.
    body = independent(ext, p)
    a = (max(body.dst)+1).bit_length()
    last = (1 << a)-1
    for op in [(0, last, 1), (2, last, 2*s), (0, 2*s, 1), (2, 2*s, last), (0, 0, -1)]:
        body.put(*op)
    cache = Region(slab, 3+3*a, 0, len(body.ops)+1)
    for gate in records(body):
        cache.push(pack(a, gate))
    cache.push(5 << (3*a))
    return cache, a


def source_words(n, p, anchor, local, a, temp, w, rng, stats):
    """Generate without inspecting the symbolic list supplied to play."""
    s, aux = n*(p+2), Counter()

    def invoke(space, k):
        for i in range(1 << a):
            role, x = divmod(i, 2*n)
            j = s+1+i
            if role >= p+2:
                yield 'const', j, 0, None
            elif role >= k+2:
                yield 'const', j, int(x == anchor), None
            elif x >= n:
                yield 'const', j, 0, None
            elif role < 2:
                yield 'const', j, 1, None
                yield 'mul', j, j, role*n+x
            else:
                yield from space.emit(role-2, n, x, j)
        yield 'body',

    offset = 0
    for event in machine(p, s, rng, aux, invoke, n):
        if event in (UP, DOWN):
            offset += 1 if event == UP else -1
            assert 0 <= offset <= 2*p
        elif event == ('body',):
            temp.n = 0
            B = local.stop.bit_length()
            charge = relocate(local, a, temp, w, s, offset, B)
            assert charge == w+local.n*(unit(B, local.n, local.width)+local.n.bit_length()+3*w+5)
            assert temp.n+1 == local.n
            # The synchronous producer fills only one moved body at a time.
            for i in range(temp.n):
                yield temp.read(i)
            j = s+offset
            yield pack(w, ('const', j, 1, None))
            yield pack(w, ('mul', j, j, j+1+2*s))
            stats.update(moved=temp.n, calls=1, local_model=charge)
        else:
            op, j, x, y = event
            if y is not None:
                x += offset if x >= s else 0
                y += offset if y >= s else 0
            yield pack(w, (op, j+offset, x, y))
    assert offset == 0 and aux['calls'] == factorial(p)
    yield 5 << (3*w)


def lengths(n, e, p, r, L, b, wide):
    # Same eight formulas as the translation fixture, with the rank of
    # the actual input order. L is supplied as a bound before the read.
    s, h = n*(p+2), (2*n-1).bit_length()
    a = (s+L-1).bit_length()
    routing = h*((2*n+e+2*n)*(3*(h+1)+1)+2*n*(h+2)+6*n)
    u = 2*((1+3*max(2*routing, 16*n)).bit_length()+1)
    v = 2*((2*r+2*r*(2*r*b)).bit_length()+1)
    return [1+routing*(2*u+1), 8*n*u, max(2*r*(2*r*b), 2*n*b), 2*r*v,
            (L+1)*(3+3*a), (s+L)*b, (L+1)*(2+3*a+2*b), s*wide]


def check():
    rng, stats, aux = Random(182560), Counter(), Counter()
    n, p, limit, r, L = 5, 3, 2, 2, 3007
    s, calls = n*(2+p), factorial(p)
    raw = [[2, 3, 4, 2], [], [1, 1], [1], [1]]
    rows = [[1]*n, [-1]*n, [0, 1, -2, 1, 1], [1, 0, 0, 2, 1], [1, 1, 2, -1, 1]]
    order = [4, 1, 0, 3, 2]
    pairs = [(x, y) for x, row in enumerate(raw) for y in row]
    for i, x in enumerate(order):
        pairs.insert(2*i, (n, x))
    src = encode(n, limit, sum(rows, []), pairs)
    assert len(src) == 153
    radius = (n*limit)**(2+p)
    primes, b, _ = screen((2*radius).bit_length())
    wide = b*len(primes)+1
    sizes = lengths(n, 8, p, r, L, b, wide)
    slab = Shared(sizes, rng)
    meter = Meter()
    packet = [1]*packet_size(n, 8)
    graph, seq, e = read(n, p, limit, src, slab.data, packet, len(src).bit_length(), meter)
    assert (graph, seq, e) == (raw, order, 8)
    assert sizes == lengths(n, e, p, r, L, b, wide)
    assert any(slab.data[:462])
    setup = slab.install(sizes)
    guard = bytes(slab.data[:slab.spans[4][0]]), bytes(slab.data[sum(sizes):])
    ext, anchor = padded(graph, seq, p, aux)
    assert anchor == 5
    for host, labels in ((graph, seq), (ext, seq+[n+i for i in seq])):
        assert max(rank([host[x] for x in xs], ys)
                   for xs, ys in cuts(labels, depth(len(host)))) == r
    # Independent recursive placement serves as an oracle only.
    code = list(records(compile_caller(ext, anchor, p, aux)))
    total, grad, pins = reference(raw, rows, aux)
    assert len(code) == L and total == -4
    print('layout', dict(bits=len(src), edges=e, rank=r, capacity=len(slab.data),
                         spans=sizes, acquire=meter.cost, install=setup), flush=True)
    modulus = 1
    for q in reversed(primes):
        local, a = cache_body(ext, p, s, slab)
        scratch = 2*(1 << a)+3*2**p
        for j in range(1, p+1):
            scratch = j*scratch+2
        size = s+scratch
        w = (size-1).bit_length()
        assert size == 957 and scratch <= L and a == 6
        temp = Region(slab, 3+3*w, local.stop, local.n-1)
        assert temp.stop <= (L+1)*(2+3*w+2*b)
        start = slab.spans[6][0]
        old = bytes(slab.data[start:start+local.stop])
        source = source_words(n, p, anchor, local, a, temp, w, rng, stats)
        # Read the signed fields from the same immutable input on every trial.
        m = Meter()
        inputs = []
        for i in range(s):
            x = m.word(len(src).bit_length(), src, 3*i, 3)
            inputs.append(-(x >> 1) if x & 1 else x >> 1)
        assert inputs == sum(rows, [])
        result, adj = play(slab, code, b, q, [x % q for x in inputs]+[0]*scratch, s,
                           range(s), source_words=source)
        assert bytes(slab.data[start:start+local.stop]) != old
        assert result == total % q and adj == [g % q for g in grad]
        local.audit(calls*local.n, local.n)
        temp.audit(calls*temp.limit, calls*temp.limit)
        stats.update(cache_access=local.slab.stats['access'], buffer_access=temp.slab.stats['access'],
                     cache_reads=calls*local.n, cache_writes=local.n, checked=L+1,
                     derivatives=s, pins=s, input_ports=m.cost)
        inv = pow(modulus, -1, q)
        for i, g in enumerate(adj):
            assert g*inputs[i] % q == pins[i] % q
            x = slab.word(7, i, wide)
            assert 0 <= x < modulus
            slab.word(7, i, wide, x+modulus*((g*inputs[i]+radius-x)*inv % q))
        slab.audit({7: (s, s)}, {7: wide})
        modulus *= q
    assert modulus > 2*radius and stats['calls'] == calls*len(primes)
    assert [slab.word(7, i, wide)-radius for i in range(s)] == pins
    slab.audit({7: (s, 0)}, {7: wide})
    assert guard == (slab.data[:slab.spans[4][0]], slab.data[sum(sizes):])
    print('producer', dict(cache=local.stop, buffer_end=temp.stop, **dict(stats)), flush=True)
    print('playback', dict(primes=len(primes), registers=size, answer=total, recovered=s,
                           **dict(slab.stats)), flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    # Memoize the adder implementation, preserving the charge of every call.
    with patch.object(reserve, 'adc', lru_cache(maxsize=524288)(reserve.adc)):
        check()
