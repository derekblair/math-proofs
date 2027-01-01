"""Packed linked records, grouped graph sums and weighted pins. Run python3 -B.

Use small non-byte-aligned words and a wider packed CRT bank. The meter
counts data bits transferred by the storage interface. The graph loops,
arithmetic, control, address calculation and oracle run in Python.
The contraction here scans endpoint pairs directly, without thin factors.
"""
from collections import Counter
from itertools import permutations
from math import factorial, isqrt, prod


class Packed:
    """Little-endian words, packed consecutively even across byte boundaries."""

    def __init__(self, width):
        self.width = width
        self.data = bytearray()
        self.end = self.reads = self.writes = 0

    def append(self, v):
        i = self.end
        self.end += 1
        # Fresh storage carries unrelated bits, including the last partial byte.
        while 8*len(self.data) < self.end*self.width:
            self.data.append(0xa5)
        self[i] = v
        return i

    def __getitem__(self, i):
        assert 0 <= i < self.end
        v = 0
        for bit in range((i+1)*self.width-1, i*self.width-1, -1):
            v = 2*v + ((self.data[bit//8] >> (bit % 8)) & 1)
            self.reads += 1
        return v

    def __setitem__(self, i, v):
        assert 0 <= i < self.end and 0 <= v < 1 << self.width
        for bit in range(i*self.width, (i+1)*self.width):
            mask = 1 << (bit % 8)
            if v & 1:
                self.data[bit//8] |= mask
            else:
                self.data[bit//8] &= ~mask
            v >>= 1
            self.writes += 1


class Trace:
    def __init__(self, q, width):
        self.m, self.q = Packed(width), q
        self.last = self.m.append(0)
        self.records = self.products = self.aliases = self.leaves = 0

    def leaf(self, value):
        self.leaves += 1
        i = self.m.append(value % self.q)
        self.m.append(0)
        return i

    def gate(self, x, y, c=1):
        m, q = self.m, self.q
        assert 0 <= c <= q and 0 < min(x, y) and max(x, y)+1 < m.end
        a, b = m[x], m[y]
        for v in (self.last, x, y, c):
            m.append(v)
        self.last = m.append((a*b if c == q else a+c*b) % q)
        m.append(0)
        self.records += 1
        self.products += c == q
        self.aliases += x == y
        return self.last

    def reverse(self, out):
        m, q, j = self.m, self.q, self.last
        m[out+1] = 1
        for _ in range(self.records):
            assert 4 < j and j+1 < m.end
            prev, x, y, c, g = m[j-4], m[j-3], m[j-2], m[j-1], m[j+1]
            assert prev == 0 or 4 < prev and prev+1 < j-4
            assert 0 < min(x, y) and max(x, y)+1 < j-4 and c <= q
            dx, dy = (m[y], m[x]) if c == q else (1, c)
            m[x+1] = (m[x+1]+g*dx) % q
            m[y+1] = (m[y+1]+g*dy) % q  # Read again even when x == y.
            j = prev
        assert j == 0


def grouped(roles, blocks=()):
    if not roles:
        yield blocks, prod((-1)**(len(b)-1)*factorial(len(b)-1) for b in blocks)
        return
    i, *tail = roles
    for k, block in enumerate(blocks):
        yield from grouped(tail, blocks[:k]+(block+(i,),)+blocks[k+1:])
    yield from grouped(tail, blocks+((i,),))


def compile_sum(t, rows, p, sites, stats):
    """For each ordered pair, sum over each block's middle independently."""
    n, q, gate = len(rows), t.q, t.gate
    ans = t.leaf(0)
    for blocks, mu in grouped(range(2, p+2)):
        terms = []
        for block in blocks:
            one = t.leaf(1)
            merged = []
            for z in range(n):
                a = one
                for i in block:
                    a = gate(a, sites[i*n+z], q)
                merged.append(a)
            terms.append(merged)
        zero = part = t.leaf(0)
        for x in range(n):
            for y in range(n):
                if x == y:
                    continue
                mids = [z for z in dict.fromkeys(rows[x]) if y in rows[z]]
                if not mids:
                    continue
                term = gate(sites[x], sites[n+y], q)
                for merged in terms:
                    value = zero
                    for z in mids:
                        value = gate(value, merged[z])
                    term = gate(term, value, q)
                part = gate(part, term)
        ans = gate(ans, part, mu % q)
        stats.update(calls=1, zero_tags=mu % q == 0)

    # A live alias test, ((a+1)^2 - a^2 - 1)/2 = a in odd characteristic.
    # Both equal-parent product records feed the seed. Also double and
    # halve by a linear record with equal parents and a rescaling.
    one = t.leaf(1)
    b = gate(ans, one)
    d = gate(gate(b, b, q), gate(ans, ans, q), q-1)
    half = (q+1)//2
    a = gate(zero, gate(d, one, q-1), half)
    out = gate(zero, gate(a, a), half)
    if q % 4 == 3:
        gate(out, out, q)  # Newer than the seeded value.
    return out


def reference(rows, weights, p):
    """Integer sum and every weighted pin by ordered injections."""
    n = len(rows)
    results = [0]*(1+len(weights))
    for image in permutations(range(n), p+2):
        x, y, *mids = image
        if all(z in rows[x] and y in rows[z] for z in mids):
            indices = [i*n+v for i, v in enumerate(image)]
            term = prod(weights[i] for i in indices)
            results[0] += term
            for i in indices:
                results[i+1] += term
    return results


def round_values(q, width, rows, p, weights, stats):
    t = Trace(q, width)
    m, size = t.m, len(weights)
    sites = [None]*size
    for j in range(size):
        i = (j+q) % size
        sites[i] = t.leaf(weights[i])
    out = compile_sum(t, rows, p, sites, stats)
    a, z, leaves = t.records, t.products, t.leaves
    assert m.end == 1+2*leaves+6*a and m.end*width < 1 << width
    assert m.reads == 2*a*width and m.writes == m.end*width
    t.reverse(out)
    assert m.reads == (9*a+2*z)*width
    assert m.writes == (m.end+1+2*a)*width
    residues = [m[out]] + [m[i]*m[i+1] % q for i in sites]
    assert m.reads == (9*a+2*z+1+2*size)*width
    stats.update(rounds=1, records=a, products=z, aliases=t.aliases,
                 literals=leaves-size, old_seeds=out != t.last,
                 read_bits=m.reads, written_bits=m.writes, modular_pins=size)
    return residues


def example(rows, p, width, stats):
    n, bound = len(rows), 3
    weights = [(i*i+3*i+v*(i+2)+2*v*v) % 7 - bound
               for i in range(p+2) for v in range(n)]
    answers = reference(rows, weights, p)
    radius = (n*bound)**(p+2)
    assert all(abs(a) <= radius for a in answers)
    count = (2*radius).bit_length()
    limit = 8*(count+2)*((count+1).bit_length()+1)
    qs = [q for q in range(3, limit+1, 2)
          if all(q % d for d in range(2, isqrt(q)+1))][:count]
    assert len(qs) == count and prod(qs) > 2*radius

    # Share the prefix product at slot 0. Bias once in the residue of
    # every round and remove the bias once after the last round.
    bank = Packed(1+count*limit.bit_length())
    bank.append(1)
    for _ in answers:
        bank.append(0)
    for q in reversed(qs):
        values = round_values(q, width, rows, p, weights, stats)
        assert values == [a % q for a in answers]
        prefix = bank[0]
        inverse = pow(prefix, -1, q)
        for j, v in enumerate(values, 1):
            old = bank[j]
            new = old + prefix*((v+radius-old)*inverse % q)
            assert new == (answers[j-1]+radius) % (prefix*q)
            bank[j] = new
        bank[0] = prefix*q
    assert [bank[i]-radius for i in range(1, bank.end)] == answers
    assert bank.reads == (count*bank.end+len(answers))*bank.width
    assert bank.writes == (count+1)*bank.end*bank.width
    stats.update(graphs=1, signed_pins=len(weights), negative=sum(a < 0 for a in answers[1:]),
                 positive=sum(a > 0 for a in answers[1:]), crt_read_bits=bank.reads,
                 crt_written_bits=bank.writes)


def controls(stats):
    # Verify the physical bit order with an independent whole-array decoder.
    for w in (1, 7, 8, 9, 17, 19, 257):
        m = Packed(w)
        words = [(1 << w)-1, 0, 1, 1 << (w-1), 0]
        for v in words:
            m.append(v)
        for i in (3, 1, 2, 4, 0):
            words[i] ^= (1 << w)-1
            m[i] = words[i]
            raw = int.from_bytes(m.data, 'little') % (1 << (w*len(words)))
            assert raw == sum(v << (j*w) for j, v in enumerate(words))
            assert [m[j] for j in range(m.end)] == words
            stats.update(overwrites=1)
    # Seed an input without any operations, then seed a late literal
    # between two operations. Its adjoint must not mark the input.
    for late in (False, True):
        t = Trace(7, 17)
        x = t.leaf(3)
        if late:
            y = t.gate(x, x, 7)
            seed = t.leaf(4)
            t.gate(y, seed, 7)
        else:
            seed = x
        t.reverse(seed)
        assert t.m[x+1] == int(not late) and t.m[seed+1] == 1
        stats.update(leaf_seeds=1)
    for fault in ('short', 'cycle', 'tag', 'valid_tag'):
        t = Trace(7, 17)
        x = t.leaf(3)
        y = t.gate(x, x, 7)
        z = t.gate(y, x)
        if fault == 'valid_tag':
            # Changing a product to a legal linear tag escapes format
            # checks. The independent marked value for x^2+x rejects it.
            t.m[y-1] = 1
            t.reverse(z)
            assert 3*t.m[x+1] % 7 != (2*3**2+3) % 7
        else:
            if fault == 'tag':
                t.m[z-1] = 8
            else:
                t.m[z-4] = 0 if fault == 'short' else z
            try:
                t.reverse(z)
            except AssertionError:
                pass
            else:
                raise AssertionError(f'accepted {fault}')
        stats.update(detected=1)


def check():
    stats = Counter()
    controls(stats)
    example([[4, 2, 3, 1, 2], [0, 2, 3, 4], [3, 4, 1], [1, 4, 2, 0], [2, 1, 0]], 3, 19, stats)
    example([[4, 2, 3, 1, 2], [5], [5, 5], [5], [5], []], 4, 17, stats)
    example([[1, 2], [2, 3], [3], []], 3, 17, stats)
    assert min(stats[k] for k in ('zero_tags', 'negative', 'positive', 'old_seeds')) > 0
    print('bit_packed', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check()
