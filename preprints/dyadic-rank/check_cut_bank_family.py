"""Run python3 -B with assertions. Check the reusable doubled heap.

Supply odd primes of sufficient product. Compare every grouped reply,
the injection gradients and the compact signed pins against integer
oracles. The observer inspects packed bits without charging the meter.
Outside Finish, field arithmetic, addresses and control use Python.
"""
from collections import Counter
from functools import lru_cache
from math import factorial, isqrt, prod
from random import Random
from unittest.mock import patch

import check_cut_bank_reserve as reserve
import check_cut_word_pivot as arithmetic
from check_bias_readback import adc
from check_cut_bank_fast import Body, Doubled, caller, caller_counts, grouped
from check_cut_bank_acquire import encode
from check_cut_bank_finish import Finish
from check_cut_bank_translate import Slab
from check_cut_bit_compiler import Heap
from check_cut_padding import padded
from check_cut_pivot import cuts, depth, rank
from check_cut_quotient import reference
from check_cut_uniform_pivot import Graph
from check_cut_uniform_square import Trace
from check_tiled import coefficients


class Watched(Body):
    """Check addresses and build a bit mask of the allowed net changes."""

    def inspect(self, ports, stats):
        m = self.m
        assert m.top*25 < 1 << 25
        mask = bytearray(len(m.data))

        def allow(i, words):
            pos, shift = divmod(25*i, 8)
            bits = ((1 << (25*words))-1) << shift
            while bits:
                mask[pos] |= bits & 255
                pos += 1
                bits >>= 8

        live = set(range(self.ports, self.ports+2*ports, 2))
        for x in live:
            allow(x+1, 1)
        j, prev = self.first, self.ports+2*ports-2
        gates = products = 0
        for _ in range(self.count):
            assert prev+1 < j-4 and j+1 < m.top
            nxt, x, y, c = (m.peek(i) for i in range(j-4, j))
            if x:
                assert x in live and y in live and c <= self.q
                gates += 1
                products += c == self.q
                if x == y:
                    stats['same_product' if c == self.q else 'same_linear'] += 1
            else:
                assert not y and c < self.q
            live.add(j)
            allow(j, 2)
            prev, j = j, nxt
        assert not j and prev == self.last and self.out in live
        assert (gates, products) == (self.ops, self.products)
        self.allowed = int.from_bytes(mask, 'little')
        assert self.allowed.bit_count() == 25*(ports+2*self.count)

    def play(self, stats):
        # Includes the caller's words, the gaps, each descriptor header,
        # the link at j-4 and the final partial byte of the live heap.
        m = self.m
        before = int.from_bytes(m.data, 'little')
        top, size = m.top, len(m.data)
        value = super().play(stats)
        assert (m.top, len(m.data)) == (top, size)
        changed = before ^ int.from_bytes(m.data, 'little')
        assert changed & ~self.allowed == 0
        stats.update(restored=self.count)
        return value


class Repeated(Watched):
    """Deliberately alias live operands and seed a nonterminal result."""

    def __init__(self, q, tensor):
        m = Heap()
        self.first = self.literals = 0
        x = self.ports = m.reserve(4)
        y = x+2
        Trace.__init__(self, m, q, tensor)
        v = self.gate(self.mul(x, x), self.gate(y, y, 2), q-1)
        self.out = self.mul(v, v)
        self.mul(x, y)
        self.count = self.ops+self.literals


def aliases(tensor):
    stats = Counter()
    for q in (3, 5, 17):
        t = Repeated(q, tensor)
        t.inspect(2, stats)
        i, m = t.ports, t.m
        for x in range(q):
            for y in range(q):
                m[i], m[i+1], m[i+2], m[i+3] = x, 0, y, 0
                v = x*x-3*y
                assert t.play(stats) == v*v % q
                assert m.peek(i+1) == 4*x*v % q and m.peek(i+3) == -6*v % q
                stats.update(replies=1)
    assert stats['same_product'] == 6 and stats['same_linear'] == 3
    print('aliases', dict(sorted(stats.items())), flush=True)


def run(raw, order, p, primes, tensor, rng, stats):
    n, limit = len(raw), 1
    s, radius = n*(p+2), n**(p+2)
    assert prod(primes) > 2*radius and len(set(primes)) == len(primes)
    for q in primes:
        assert q >= 3 and all(q % d for d in range(2, isqrt(q)+1))
    rows = [[1]*n, [-1]*n]+[[int(i != j) for i in range(n)] for j in range(1, p+1)]
    if n == 8:
        rows[0] = [1, -1, 1, 1, 1, -1, 1, -1]
    total, grad, pins = reference(raw, rows, stats)
    zeros = sum(x == 0 and v != 0 for x, v in zip(sum(rows, []), grad, strict=True))
    assert n == 1 or (zeros and total < 0)
    calls = list(grouped(raw, rows, p))
    assert len(calls) == factorial(p)
    pairs = [(x, y) for x, row in enumerate(raw) for y in row]
    rng.shuffle(pairs)
    for i, x in enumerate(order):
        pairs.insert(2*i, (n, x))
    src = encode(n, limit, sum(rows, []), pairs)
    m = Heap()
    g = Graph(m, n, p, limit, src)
    double = Doubled(g)
    mark = m.top
    prefix = [m.peek(i) for i in range(mark)]
    ext, anchor = padded(raw, order, p, Counter())
    seq = order+[n+x for x in order]
    assert double.anchor == anchor
    for i, x in enumerate(seq):
        assert m.peek(double.order+i) == x
        lo, hi = m.peek(double.offset+i), m.peek(double.offset+i+1)
        assert [m.peek(j) for j in range(lo, hi)] == [j for j, y in enumerate(seq) if y in ext[x]]
    b = max(primes).bit_length()
    wide = b*len(primes)+1
    slab = Slab([0]*5+[s*b, 0, s*wide], 3, 5, rng, Counter())
    finish = Finish(slab, n, p, b, wide, radius)
    cr, cw, steps, products = caller_counts(n, p)
    ranks = []
    for q in primes:
        m.resume(mark)
        st = Counter()
        body = Watched(double, p, q, tensor, st)
        body.inspect(2*s, st)
        r = max(rank([ext[x] for x in a], z, q) for a, z in cuts(seq, depth(2*n)))
        assert st['rank'] == r
        ranks.append(r)
        expected = iter(calls)

        def observe(answer):
            want = next(expected)
            assert [m.peek(answer+i) for i in range(s+1)] == [v % q for v in want]
            st.update(grouped_gradients=s)

        reads, writes = m.reads, m.writes
        out = caller(g, double, p, body, rng, observe, st)
        assert next(expected, None) is None and st['calls'] == len(calls)
        assert st['restored'] == st['played'] == body.count*len(calls)
        assert (st['vector_steps'], st['initializer_products']) == (steps, products)
        assert m.peek(out) == total % q
        for i, v in enumerate(grad):
            x = m[out+1+i]
            assert x == v % q
            slab.word(5, i, b, x)
        assert m.reads-reads == 25*(st['playback_reads']+cr)
        assert m.writes-writes == 25*(st['playback_writes']+cw)
        assert st['heap_peak']*25 < 1 << 25 and prefix == [m.peek(i) for i in range(mark)]
        slab.audit({5: (0, s)}, {5: b})
        finish.step(q, g.weight)
        print('round', n, p, q, r, body.count, st['calls'], st['heap_peak'], flush=True)
        stats['heap_peak'] = max(stats['heap_peak'], st['heap_peak'])
        for k in ('calls', 'descriptors', 'restored', 'grouped_gradients', 'tiles',
                  'same_product', 'same_linear', 'playback_reads', 'playback_writes'):
            stats[k] += st[k]
        stats.update(rounds=1, gradients=s, caller_reads=cr, caller_writes=cw)
    assert ranks == {1: [1], 5: [1], 6: [2], 8: [3, 4]}[n]
    finish.compact()
    assert [finish.read(*divmod(i, n)) for i in range(s)] == pins
    assert finish.modulus == prod(primes)
    assert g.meter.cost == (len(src)+(2*len(primes)-1)*s*g.h)*(2*g.b+1)
    assert slab.stats['access'] == finish.stats['access']+s*len(primes)*finish.rate(5, b)
    stats.update(files=1, columns=finish.stats['columns'], live_zero_inputs=zeros)
    print('signed', n, p, len(src), total, zeros, flush=True)


def check():
    rng, stats, tensor = Random(182634), Counter(), coefficients()
    aliases(tensor)
    big = 1_000_003
    dense = [[y for y in range(8) if x % 4 != y % 4] for x in range(8)]
    for raw, order, p, qs in (
            ([[]], [0], 3, [3]),
            ([[1, 2, 3, 3], [4, 2], [4, 1], [4], [3]], [2, 1, 4, 0, 3], 3, [big]),
            ([[1, 2, 3, 4, 1], [5], [5], [5], [5, 5], []], [4, 0, 3, 5, 1, 2], 4, [big]),
            (dense, [3, 0, 2, 1, 6, 5, 7, 4], 4, [3, big])):
        run(raw, order, p, qs, tensor, rng, stats)
    assert stats['cancelled'] and stats['negative']
    print('family', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    ripple = lru_cache(maxsize=262144)(adc)
    with patch.object(reserve, 'adc', ripple), patch.object(arithmetic, 'adc', ripple):
        check()
