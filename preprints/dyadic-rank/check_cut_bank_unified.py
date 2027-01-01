"""Run python3 -B with assertions. One heap from input bits through signed answers.

Put variable-width fields below the 25-bit compiler, descriptor and caller
arrays. Read the total and unscaled gradient straight from the collision
slots. Keep a shared CRT modulus, visit the screened primes only until the
product is sufficient and compact the signed answers over their own digits.
The tensor, scalar arithmetic, recursion and control use Python. Counters
measure logical transfers and CRT adder columns, excluding oracle reads.
"""
from collections import Counter
from functools import lru_cache
from math import factorial
from random import Random
from unittest.mock import patch

import check_cut_bank_choices as choices
import check_cut_word_pivot as arithmetic
from check_archive import search
from check_bias_readback import adc, invert
from check_cut_bank_acquire import encode
from check_cut_bank_family import Watched
from check_cut_bank_fast import Doubled, caller, caller_counts
from check_cut_bank_finish import multiply, reduce_word
from check_cut_bit_compiler import Heap
from check_cut_odd import screen
from check_cut_quotient import reference
from check_cut_uniform_pivot import Graph
from check_tiled import coefficients


class Bits:
    """A bit range inside the heap. Slices are for unmetered guard checks."""

    def __init__(self, m, start, size):
        assert 25 <= start <= start+size <= 25*m.top
        self.data, self.start, self.size = m.data, start, size
        self.reads = self.writes = 0

    def __len__(self):
        return self.size

    def peek(self, i):
        assert 0 <= i < self.size
        j, bit = divmod(self.start+i, 8)
        return self.data[j] >> bit & 1

    def __getitem__(self, i):
        if isinstance(i, slice):
            return bytes(self.peek(j) for j in range(*i.indices(self.size)))
        self.reads += 1
        return self.peek(i)

    def __setitem__(self, i, value):
        assert 0 <= i < self.size and value in (0, 1)
        j, bit = divmod(self.start+i, 8)
        self.data[j] = (self.data[j] & ~(1 << bit)) | (value << bit)
        self.writes += 1

    def word(self, i, w, value=None):
        if value is None:
            return sum(self[i*w+j] << j for j in range(w))
        assert 0 <= value < 1 << w
        for j in range(w):
            self[i*w+j] = value >> j & 1

    def audit(self, reads, writes):
        assert (self.reads, self.writes) == (reads, writes)


def layout(m, widths):
    # Dirty guards bracket the unaligned variable-width fields.
    m.reserve((3+sum(widths)+7+24)//25, m.mask)
    start = 25
    spans = []
    for size in [3, *widths, 25*(m.top-1)-3-sum(widths)]:
        spans.append(Bits(m, start, size))
        start += size
    assert start == 25*m.top
    return spans


def sieve(flags, primes, t, b):
    N = len(flags)-1
    for i in range(N+1):
        flags[i] = 0
    for d in range(2, N+1):
        for j in range(2*d, N+1, d):
            flags[j] = 1
    used = 0
    for q in range(3, N+1, 2):
        if used == t:
            break
        if not flags[q]:
            primes.word(used, b, q)
            used += 1
    # The comparison sieve never supplies a prime to the caller.
    qs, width, _ = screen(t)
    assert used == t and b == width
    assert all(sum(primes.peek(i*b+j) << j for j in range(b)) == q
               for i, q in enumerate(qs))
    flags.audit((qs[-1]-1)//2 if t else 0, N+1+sum(N//d-1 for d in range(2, N+1)))


def collide(g, double, p, q, tensor, area, rng, stats):
    """Reuse all descriptor addresses and the same packed collision interval."""
    class Workspace(choices.Workspace):
        def __init__(self, p, rng):
            super().__init__(p, rng)
            assert self.end < len(area)
            self.data = area
            self.guard = area[:self.base], area[self.end:]

    m, n, st = g.m, g.n, Counter()
    body = Watched(double, p, q, tensor, st)
    body.inspect(2*n*(p+2), st)
    r, w, bits = m.reads, m.writes, area.reads+area.writes
    with patch.object(choices, 'Workspace', Workspace):
        out = caller(g, double, p, body, rng, lambda _: None, st)
    cr, cw, steps, products = caller_counts(n, p)
    # caller_counts includes the s gradient reads made by the next step.
    assert m.reads-r == 25*(cr-n*(p+2)+st['playback_reads'])
    assert m.writes-w == 25*(cw+st['playback_writes'])
    assert (steps, products) == (st['vector_steps'], st['initializer_products'])
    assert area.reads+area.writes-bits == st['bits']
    assert st['calls'] == factorial(p)
    assert st['played'] == st['restored'] == st['calls']*body.count
    assert 25*st['heap_peak'] < 1 << 25
    stats['peak_words'] = max(stats['peak_words'], st['heap_peak'])
    for name in ('calls', 'restored', 'descriptors', 'tiles', 'short', 'long'):
        stats[name] += st[name]
    return out, st['rank']


def update(g, out, modulus, acc, B, q, b, k, s, stats):
    """The total uses the same CRT step as the pins, without a weight."""
    w = arithmetic.Words(q, b)
    old = modulus.word(0, k)
    shift = reduce_word(w, B, k)
    inv = w.reciprocal(reduce_word(w, old, k))
    new = multiply(w, old, k, q, b)
    assert old <= 2*B and new < 1 << k
    for i in range(s+1):
        value = g.m[out+i]
        assert value < q
        if i:
            value = w.times(g.weight(i-1) % q, value)
        x = acc.word(i, k)
        neg = w.times(reduce_word(w, x, k), q-1)
        digit = w.times(w.plus(w.plus(value, shift), neg), inv)
        y = w.ripple(k, x, multiply(w, old, k, digit, b))
        assert x < old and y < new and y % old == x and y % q == (value+B) % q
        acc.word(i, k, y)
    modulus.word(0, k, new)
    common = 8*(b+1)*k+2*b*w.mul+2*k*b
    local = 4*(b+1)*k+2*w.add+2*w.mul+2*k*b+k
    assert w.columns == common+(s+1)*local+s*w.mul
    stats.update(crt_columns=w.columns, updates=s+1)


def run(raw, order, rows, tensor, rng, stats):
    n, p = len(raw), len(rows)-2
    weights = sum(rows, [])
    s, limit = n*(p+2), max(map(abs, weights))
    pairs = [(x, y) for x, row in enumerate(raw) for y in row]
    rng.shuffle(pairs)
    for j, x in enumerate(order):
        pairs.insert(2*j, (n, x))
    src = encode(n, limit, weights, pairs)
    B = (n*limit)**(p+2)
    t = (2*B).bit_length()
    N = search(t+1)
    b = (N-1).bit_length()
    # Before the last update m <= 2B. Every prime is strictly below 2^b.
    k = t+b
    v, u = p.bit_length(), (2*p-2).bit_length()
    m = Heap()
    spans = layout(m, [len(src), N+1, t*b, 16+p*v+(4*p-2)*u, k, (s+1)*k])
    left, file, flags, primes, area, modulus, acc, right = spans
    for i, bit in enumerate(src):
        file[i] = bit
    sieve(flags, primes, t, b)
    modulus.word(0, k, 1)
    for i in range(s+1):
        acc.word(i, k, 0)
    frozen = [x[:] for x in (left, file, flags, primes, right)]
    graph = m.top
    g = Graph(m, n, p, limit, file)
    double = Doubled(g)
    mark = m.top
    saved = [m.peek(i) for i in range(graph, mark)]
    total, grad, pins = reference(raw, rows, stats)
    want = [total]+pins
    ranks = []
    while modulus.word(0, k) <= 2*B:
        i = len(ranks)
        assert i < t
        # Exercise characteristic three first, then pop from the high end.
        q = primes.word(t-i if i else 0, b)
        m.resume(mark)
        out, rank = collide(g, double, p, q, tensor, area, rng, stats)
        ranks.append(rank)
        assert [m.peek(out+j) for j in range(s+1)] == [x % q for x in [total]+grad]
        assert saved == [m.peek(i) for i in range(graph, mark)]
        r = m.reads
        update(g, out, modulus, acc, B, q, b, k, s, stats)
        assert m.reads-r == 25*(s+1)
        product = sum(modulus.peek(j) << j for j in range(k))
        for i, x in enumerate(want):
            assert sum(acc.peek(i*k+j) << j for j in range(k)) == (x+B) % product
        assert frozen == [x[:] for x in (left, file, flags, primes, right)]
        stats.update(rounds=1, zero_total_live=total % q == 0 and any(x % q for x in grad))

    width = B.bit_length()+1
    tail = acc[(s+1)*width:]
    mask, fee = invert(B)
    for i in range(s+1):
        x = acc.word(i, k)
        assert x <= 2*B and width <= k
        y, cost = adc(width, x, mask, 1)
        acc.word(i, width, y)
        fee += cost
    assert tail == acc[(s+1)*width:] and fee == width-1+(s+1)*width
    got = [acc.word(i, width)-(1 << (width-1)) for i in range(s+1)]
    assert got == want
    assert all(sum(got[j*n+1:(j+1)*n+1]) == got[0] for j in range(p+2))
    assert frozen == [x[:] for x in (left, file, flags, primes, right)]
    h = len(ranks)
    edges, merges, digits, endpoints, links = choices.counts(p, n)
    writes = edges*v+(4*p*factorial(p)+2*merges)*u
    area.audit(h*(digits*v+(endpoints+links)*u-writes), h*writes)
    file.audit(len(src)+(2*h-1)*s*g.h, len(src))
    primes.audit(h*b, t*b)
    modulus.audit((2*h+1)*k, (h+1)*k)
    acc.audit((s+1)*((h+1)*k+width), (s+1)*((h+1)*k+width))
    stats.update(files=1, crt_columns=fee, prefix_bits=sum(x.reads+x.writes for x in spans),
                 heap_bits=m.reads+m.writes, stored_primes=t, choice_bits=area.reads+area.writes,
                 live_zero_weights=sum(x == 0 and y != 0 for x, y in zip(weights, grad, strict=True)))
    print('signed', n, p, B, k, ranks, total, sum(v < 0 for v in pins), flush=True)
    return ranks


def check():
    tensor, rng, stats = coefficients(), Random(182658), Counter()
    run([[]], [0], [[0]]*5, tensor, rng, stats)
    run([[1, 2, 3, 4, 1], [5], [5], [5], [5, 5], []], [4, 0, 3, 5, 1, 2],
        [[1]*6, [-1]*6]+[[int(x != j) for x in range(6)] for j in range(1, 5)],
        tensor, rng, stats)
    dense = [[y for y in range(8) if x % 4 != y % 4] for x in range(8)]
    order = [3, 0, 2, 1, 6, 5, 7, 4]
    weights = Random(182669)
    rows = [[weights.randint(-1, 1) for _ in order] for _ in range(6)]
    ranks = run(dense, order, rows, tensor, rng, stats)
    assert ranks == [3]+[4]*(len(ranks)-1)
    assert all(stats[x] for x in ('negative', 'zero_total_live', 'live_zero_weights', 'short', 'long'))
    print('unified', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    with patch.object(arithmetic, 'adc', lru_cache(maxsize=262144)(adc)):
        check()
