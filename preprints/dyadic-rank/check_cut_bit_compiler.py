"""Fast grouped compiler and linked playback on the same packed heap.

Run python3 -B. Test every grouped source *before* cancellation against
the filtered raw assignments. The observer and its shadow adjoints have
no part in computing the signed output. Count logical word transfers,
including the arrays between the linked records. Loop control, partition
enumeration, field operations and address calculations use Python.
"""
from collections import Counter
from itertools import product
from math import factorial, prod
from struct import Struct
from unittest.mock import patch

import check_cut_uniform as fast
from check_cut_bank_acquire import encode
from check_cut_bit_packed import Packed, Trace, reference
from check_cut_bit_rounds import odd_primes, partitions
from check_cut_uniform_pivot import Graph
from check_tiled import coefficients


class Heap(Packed):
    """A 25-bit word from any bit offset fits in four consecutive bytes.

    Each write preserves the other seven bits. Padding at the high-water
    mark is dirty, including after winding the cursor back between primes.
    The meter counts requested bits, not Python's byte fetches.
    """
    window = Struct('<I')
    mask = (1 << 25) - 1

    def __init__(self):
        super().__init__(25)
        self.scratch = bytearray()
        self.gap_reads = self.gap_writes = 0
        self.sweep = None
        self.push(0)

    @property
    def top(self):
        return self.end

    def peek(self, i):
        assert 0 <= i < self.end
        j, shift = divmod(25*i, 8)
        return (self.window.unpack_from(self.data, j)[0] >> shift) & self.mask

    def __getitem__(self, i):
        self.reads += 25
        self.gap_reads += self.scratch[i]
        return self.peek(i)

    def __setitem__(self, i, v):
        if self.sweep is None:
            assert self.scratch[i]  # A later call cannot change live records.
            self.gap_writes += 1
        else:
            assert i-1 in self.sweep  # Only adjoints are writable now.
        self.store(i, v)

    def store(self, i, v):
        assert 0 <= i < self.end and 0 <= v <= self.mask
        j, shift = divmod(25*i, 8)
        old = self.window.unpack_from(self.data, j)[0]
        self.window.pack_into(self.data, j, (old & ~(self.mask << shift)) | (v << shift))
        self.writes += 25

    def append(self, v, scratch=False):
        i = self.end
        if (25*i)//8 + 4 > len(self.data):
            self.data.extend(b'\xa5'*4096)
        self.end += 1
        self.store(i, v)
        self.scratch.append(scratch)
        self.gap_writes += scratch
        return i

    def push(self, v):
        return self.append(v, True)

    def resume(self, mark):
        self.end = mark
        del self.scratch[mark:]
        self.sweep = None

    def reserve(self, size, fill=0):
        base = self.end
        for _ in range(size):
            self.push(fill)
        return base


class Linked(fast.Trace):
    """Reuse the tile emitter, but issue and sweep the packed format."""

    def __init__(self, m, q, tensor):
        self.live = set()
        self.records = self.leaves = self.aliases = 0
        super().__init__(m, q, tensor)

    def leaf(self, value):
        i = Trace.leaf(self, value)
        self.live.add(i)
        return i

    def gate(self, x, y, c=1):
        assert x in self.live and y in self.live
        i = Trace.gate(self, x, y, c)
        self.live.add(i)
        self.ops += 1
        return i

    def gaps(self):
        # Only for the forward pass. Subtract both operand reads, six
        # writes per record and both writes of every literal.
        return (self.m.reads//25 - 2*self.ops,
                self.m.writes//25 - 6*self.ops - 2*self.leaves)


def masses(rows, p, weights, words):
    """Use all loose assignments, including collisions across blocks."""
    n = len(rows)
    result = {w: [0]*(1+len(weights)) for w in words}
    for image in product(range(n), repeat=p+2):
        x, y, *zs = image
        if x == y or any(z not in rows[x] or y not in rows[z] for z in zs):
            continue
        ids = [i*n+v for i, v in enumerate(image)]
        term = prod(weights[i] for i in ids)
        for w, pins in result.items():
            if all(w[i] != w[j] or zs[i] == zs[j] for i in range(p) for j in range(i)):
                pins[0] += term
                for i in ids:
                    pins[i+1] += term
    return result


def verify_source(t, start, before, count, out, sites, expected):
    """Shadow sweep of one disjoint call. Shared inputs are the only
    allowed external parents, so this is the full marked derivative.
    The observer uses unmetered reads and leaves the heap untouched."""
    q, get, j = t.q, t.m.peek, t.last
    inputs = {t.zero, t.one, *sites}
    assert out in t.live and (out >= start or out in inputs)
    grad = {out: 1}
    for _ in range(t.records-count):
        assert start+4 <= j and j in t.live
        prev, x, y, c = get(j-4), get(j-3), get(j-2), get(j-1)
        assert c <= q and prev < j-4
        for i in (x, y):
            assert i in t.live and i+1 < j-4 and (i >= start or i in inputs)
        a, b, z = get(x), get(y), grad.get(j, 0)
        assert get(j) == (a*b if c == q else a+c*b) % q and get(j+1) == 0
        grad[x] = (grad.get(x, 0) + z*(b if c == q else 1)) % q
        grad[y] = (grad.get(y, 0) + z*(a if c == q else c)) % q
        j = prev
    assert j == before
    actual = [get(out)] + [get(i)*grad.get(i, 0) % q for i in sites]
    assert actual == [v % q for v in expected]


def measured(t, stats, phase, f):
    def call(*args):
        r, w = t.gaps()
        answer = f(*args)
        a, b = t.gaps()
        assert r <= a and w <= b
        stats[phase+'_reads'] += a-r
        stats[phase+'_writes'] += b-w
        return answer
    return call


def compile_round(g, p, q, tensor, words, expected, consume, stats):
    m, n = g.m, g.n
    reads, writes, first = m.reads, m.writes, m.top
    gap_reads, gap_writes = m.gap_reads, m.gap_writes
    t = Linked(m, q, tensor)
    sites = range(m.top, m.top+2*(p+2)*n, 2)
    for i, slot in enumerate(sites):
        address = t.leaf(g.weight(i))
        assert address == slot
    table = m.reserve(2*len(words))

    def weight(role, x):
        return sites[0]+2*(role*n+m[g.order+x])

    st = Counter()
    with patch.object(fast, 'factor', measured(t, st, 'factor', fast.factor)), \
            patch.object(fast, 'contract', measured(t, st, 'contract', fast.contract)):
        for k, w in enumerate(words):
            # In Pattern.images, role i is at position i of w even
            # though restricted growth opens the blocks from the right.
            blocks = tuple(tuple(i for i in range(p) if w[i] == j)
                           for j in range(max(w)+1))
            c = 1
            for i in reversed(range(p)):
                old = w[i+1:].count(w[i])
                if old:
                    c = -old*c % q
            assert c == prod((-1)**(len(b)-1)*factorial(len(b)-1) for b in blocks) % q
            start, before, count = m.top, t.last, t.records
            out = fast.independent(g, t, p, blocks, weight, st)
            m[table+2*k], m[table+2*k+1] = out, c
            verify_source(t, start, before, count, out, sites, expected[w])
            st.update(sources=1, marked=len(sites), zero_coefficients=c == 0)

    # Section 610. All the sources already exist, including terms whose
    # coefficient vanishes in this characteristic.
    end = m.top
    out = t.leaf(0)
    for k in reversed(range(len(words))):
        out = t.gate(out, m[table+2*k], m[table+2*k+1])
    assert m.top == end + 2 + 6*len(words)
    assert m.top*25 < 1 << 25 and t.ops == t.records
    assert m.top-first <= fast.budget(n, g.e, p, max(1, st['rank']))
    a, z, l = t.ops, t.products, t.leaves
    r, w = t.gaps()
    r, w = r-reads//25, w-writes//25
    extra = m.top-first-6*a-2*l
    assert 0 <= extra <= w
    assert r >= st['factor_reads']+st['contract_reads']
    assert w >= st['factor_writes']+st['contract_writes']
    m.sweep = t.live
    Trace.reverse(t, out)
    assert m.reads-reads == 25*(r+9*a+2*z)
    assert m.writes-writes == 25*(w+2*l+8*a+1)
    consume(0, m[out])
    for i, slot in enumerate(sites, 1):
        consume(i, m[slot]*m[slot+1] % q)
    assert m.reads-reads == 25*(r+9*a+2*z+1+2*len(sites))
    assert (r, w) == (m.gap_reads-gap_reads, m.gap_writes-gap_writes)
    st.update(primes=1, gates=a, products=z, leaves=l, gap_words=extra,
              gap_reads=r, gap_writes=w, modular_pins=len(sites))
    rank = st.pop('rank', 0)
    stats.update(st)
    stats['peak'] = max(stats['peak'], m.top)
    return rank


def example(rows, order, p, tensor, total):
    n, stats = len(rows), Counter()
    pairs = [(x, y) for x, row in enumerate(rows) for y in row]
    for i, x in enumerate(order):
        pairs.insert(min(2*i, len(pairs)), (n, x))
    z = [(-1)**((i+1)*(x+1)+x//3) for i in range(p+2) for x in range(n)]
    z[n-1] = z[-n+2] = 0
    words = partitions(p)
    expected, signed = masses(rows, p, z, words), reference(rows, z, p)
    m = Heap()
    g = Graph(m, n, p, 1, encode(n, 1, z, pairs))
    mark = m.top
    prefix_words = [m.peek(i) for i in range(mark)]
    assert [m.peek(g.order+i) for i in range(n)] == order
    assert mark <= 2+3*n+3*g.e
    stats.update(setup_reads=m.reads//25, setup_writes=m.writes//25)
    radius = n**(p+2)
    count = (2*radius).bit_length()
    limit = 8*(count+2)*((count+1).bit_length()+1)
    qs = odd_primes(limit, count)
    bank = Packed(1+count*limit.bit_length())
    bank.append(1)
    for _ in signed:
        bank.append(0)
    for q in reversed(qs):
        m.resume(mark)
        prefix = bank[0]
        inverse = pow(prefix, -1, q)

        def consume(i, a):
            assert a == signed[i] % q
            x = bank[i+1]
            y = x + prefix*((a+radius-x)*inverse % q)
            assert y == (signed[i]+radius) % (prefix*q)
            bank[i+1] = y

        rank = compile_round(g, p, q, tensor, words, expected, consume, stats)
        assert [m.peek(i) for i in range(mark)] == prefix_words
        if n == 8:
            assert rank == (3 if q == 3 else 4)
        bank[0] = prefix*q
    assert prod(qs) > 2*radius
    assert [bank[i]-radius for i in range(1, bank.end)] == signed
    assert bank.reads == (count*bank.end+len(signed))*bank.width
    assert bank.writes == (count+1)*bank.end*bank.width
    stats.update(signed_pins=len(z), negative=sum(a < 0 for a in signed[1:]),
                 positive=sum(a > 0 for a in signed[1:]), input_cost=g.meter.cost,
                 read_bits=m.reads, written_bits=m.writes,
                 crt_read_bits=bank.reads, crt_written_bits=bank.writes)
    print('case', n, p, g.e, signed[0], stats['primes'], stats['marked'],
          stats['peak'], flush=True)
    total['peak'] = max(total['peak'], stats.pop('peak'))
    total.update(stats)


def check():
    # Cross-check the byte-window implementation against bit-by-bit
    # transfers at all eight offsets, including reversed overwrites.
    m, b = Heap(), Packed(25)
    b.append(0)
    for i in range(1, 32):
        m.push(i**4)
        b.append(i**4)
    for i in reversed(range(32)):
        m[i] = b[i] = m.mask ^ (i**4)
        assert m.data[:len(b.data)] == b.data
        assert m[i] == b[i]
    tensor, stats = coefficients(), Counter()
    example([[], [], []], [1, 0, 2], 3, tensor, stats)
    # A rank-one root direction triggers the rank-48 tensor with fringe tiles.
    # The opposite direction uses the short loop. Duplicate occurrences
    # are kept in the file. The supplied order swaps two middle images.
    example([[1, 2, 3, 3, 4, 5], [3, 4, 5], [3, 4, 5], [5, 0], [5, 1], [2]],
            [0, 2, 1, 3, 4, 5], 4, tensor, stats)
    # J-I drops rank at three. Derive both factors again in each field.
    example([[y for y in range(8) if x % 4 != y % 4] for x in range(8)],
            list(range(8)), 4, tensor, stats)
    assert min(stats[k] for k in ('short', 'nontrivial', 'skips', 'zero_coefficients',
                                  'marked', 'negative', 'positive', 'factor_writes',
                                  'contract_writes')) > 0
    print('bit_compiler', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check()
