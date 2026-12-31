"""Drive every playback word through the actual absolute-address port.

Run with python3 -B and assertions. Use code from the destructive independent
pair fixture, not the rank-48 compiler. Only spans 4 through 7 participate.
The local offsets, arithmetic and separate oracles use Python integers.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random
from unittest.mock import patch

import check_cut_bank_reserve as reserve

from check_cut_bank_reserve import absolute, install
from check_cut_link import compile_caller
from check_cut_odd import screen
from check_cut_padding import independent, padded
from check_cut_pivot import cuts, depth, rank
from check_cut_quotient import reference
from check_cut_records import STOP, decode, dirty, encode, frame_image, tangent
from check_cut_source import encode as pack


class Slab:
    def __init__(self, widths, base, tail, rng, stats):
        self.data = dirty(rng, base+sum(widths)+tail)
        self.spans, setup, ok = install(self.data, base, widths)
        assert ok == 'ok'
        self.a = len(self.data).bit_length()
        assert setup == 8*(4*self.a+7)+self.a+3+2*self.a+sum(widths)*(3*self.a+3)+1
        # Dirty all earlier work and the slack in every shorter view.
        lo, hi = self.spans[0][0], self.spans[7][0]
        self.data[lo:hi] = dirty(rng, hi-lo)
        self.stats, self.count, self.charge = stats, Counter(), 0
        stats.update(setup=setup, capacity=len(self.data))

    def word(self, bank, i, w, value=None):
        assert i >= 0 and w > 0 and (value is None or 0 <= value < 1 << w)
        result, fee = absolute(self.data, self.spans, bank, i*w, w, value)
        self.count[bank, value is None] += 1
        self.charge += fee
        self.stats['bits'] += w
        return result

    def audit(self, expected, widths):
        assert self.count == Counter({(bank, read): count for bank, (r, w) in expected.items()
                                     for read, count in ((True, r), (False, w))})
        charge = 0
        for bank, (r, w) in expected.items():
            rate = (bank+1)*6+(2*self.a+1)*(1+widths[bank])
            charge += rate*(r+w)
            self.stats[f'bank{bank}'] += r+w
        assert self.charge == charge
        self.stats.update(transfers=sum(self.count.values()), access=charge)
        self.count.clear()
        self.charge = 0


def play(slab, code, b, q, values, output, queries, source_words=None):
    """No local-bank views drive the execution. Only the audits use slices."""
    size = len(values)
    a, length = (size-1).bit_length(), len(code)
    m, s, w = length+1, 3+3*a, 2+3*a+2*b
    orig = bytes(slab.data)
    widths = {4: s, 5: b, 6: w}
    # An optional packed producer supplies every record including its stop.
    if source_words is None:
        for i, op in enumerate(code):
            slab.word(4, i, s, pack(a, op))
        slab.word(4, length, s, 5 << (3*a))
    else:
        for i, word in zip(range(m), source_words, strict=True):
            assert word == (pack(a, code[i]) if i < length else 5 << (3*a))
            slab.word(4, i, s, word)
    for i in range(m):
        z = slab.word(4, i, s)
        z, right = divmod(z, 1 << a)
        z, left = divmod(z, 1 << a)
        tag, j = divmod(z, 1 << a)
        if tag >= 5:
            assert tag == 5 and i == length and not (j or left or right)
            slab.word(6, i, w, encode(a, b, STOP))
            break
        record = ((0, j, left, right, (0, 1, q-1)[tag], 0) if tag < 3
                  else (tag-2, j, left, right, 0, 0))
        slab.word(6, i, w, encode(a, b, record))
    else:
        raise AssertionError('missing stop')
    slab.stats['staging'] += slab.charge
    slab.audit({4: (m, m), 6: (0, m)}, widths)

    # Read both operands before the overwrite. Literals need no reads.
    for i, x in enumerate(values):
        slab.word(5, i, b, x)
    for pos in range(m):
        op, j, left, right, c, _ = decode(a, b, slab.word(6, pos, w))
        if op == 3:
            break
        assert max(j, left, right) < size
        x = y = 0
        if op:
            x = slab.word(5, left, b)
            y = slab.word(5, right, b)
        val = c if not op else (x+y if op == 1 else x*y) % q
        frame = (op, j, left, right, x if op == 2 else 0, y if op == 2 else 0)
        slab.word(6, pos, w, encode(a, b, frame))
        slab.word(5, j, b, val)
    else:
        raise AssertionError('missing halt')
    assert pos == length
    result = slab.word(5, output, b)
    ref, frames = frame_image(a, b, q, code, values)
    start = slab.spans[6][0]
    assert slab.data[start:start+m*w] == frames and result == ref[output]

    for i in range(size):
        slab.word(5, i, b, int(output == i))
    for i in reversed(range(pos)):
        op, j, left, right, x, y = decode(a, b, slab.word(6, i, w))
        if op:
            g = slab.word(5, j, b)
        slab.word(5, j, b, 0)
        if op:
            # All three indices may agree. The second increment must see the first.
            for addr, gain in ((left, y), (right, x)):
                old = slab.word(5, addr, b)
                slab.word(5, addr, b, (old+g*(gain if op == 2 else 1)) % q)
    adj = [slab.word(5, i, b) for i in queries]
    binary = sum(op != 'const' for op, *_ in code)
    slab.audit({5: (5*binary+1+len(queries), 2*size+2*length+2*binary),
                6: (2*length+1, length)}, widths)
    for bank, used in ((4, m*s), (5, size*b), (6, m*w)):
        lo, hi = slab.spans[bank]
        assert lo+used <= hi and orig[lo+used:hi] == slab.data[lo+used:hi]
    lo, hi = slab.spans[4][0], slab.spans[6][1]
    assert orig[:lo] == slab.data[:lo] and orig[hi:] == slab.data[hi:]
    slab.stats.update(runs=1, gates=length, binary=binary, queries=len(adj), zero_width=not a)
    return result, adj


def small(rng, stats):
    # Reuse the same physical plan and dirty suffixes at changing widths.
    slab = Slab([0, 0, 6, 0, 7*9, 3*5, 7*18, 0], 0, 0, rng, stats)
    for size in (1, 2, 3):
        ids = range(size)
        alphabet = [('const', i, z, None) for i in ids for z in (-1, 0, 1)]
        alphabet.extend(product(('add', 'mul'), ids, ids, ids))
        for code in [[], *([op] for op in alphabet)]:
            for j in ids:
                q = rng.choice((2, 3, 17))
                x = [rng.randrange(q) for _ in ids]
                y, g = tangent(code, q, x, j)
                assert play(slab, code, 5, q, x, j, ids) == (y[j], g)
    for length in (6, 3, 1, 0):
        for _ in range(8):
            code = rng.choices(alphabet, k=length)
            x = [rng.randrange(17) for _ in ids]
            y, g = tangent(code, 17, x, 0)
            assert play(slab, code, 5, 17, x, 0, ids) == (y[0], g)


def signed(rng, stats):
    raw = [[2, 3, 4, 2], [], [1, 1], [1], [1]]
    n, p, r = len(raw), 3, 1
    rows = [[1]*n, [-1]*n, [0, 1, -2, 1, 1], [1, 0, 0, 2, 1], [1, 1, 2, -1, 1]]
    aux = Counter()
    total, grad, pins = reference(raw, rows, aux)
    order = list(reversed(range(n)))
    ext, anchor = padded(raw, order, p, aux)
    for graph, seq in ((raw, order), (ext, order+[n+i for i in order])):
        assert max(rank([graph[x] for x in xs], ys)
                   for xs, ys in cuts(seq, depth(len(graph)))) == r
    t = compile_caller(ext, anchor, p, aux)
    code = [(('add' if op == 1 else 'mul'), j, j, x) if op else ('const', j, x, None)
            for op, j, x in zip(t.ops, t.dst, t.src, strict=True)]
    # The private fixture exercises the last register of its next full file.
    private = 1 << (max(independent(ext, p).dst)+1).bit_length()
    scratch = 2*private + 3*2**p
    for j in range(1, p+1):
        scratch = j*scratch + 2
    s, L = n*(2+p), len(code)
    size = s+scratch
    assert private == 64 and max(t.dst) < size and scratch <= L and aux['calls'] == 6
    radius = (2*n)**(p+2)
    qs, b, _ = screen((2*radius).bit_length())
    a, wide = (s+L-1).bit_length(), b*len(qs)+1
    # Use the eight lengths at actual code allowance L, with doubled directory.
    h = (2*n-1).bit_length()
    routing = h*((2*n+sum(map(len, ext)))*(3*(h+1)+1)+2*n*(h+2)+6*n)
    u = 2*((1+3*max(2*routing, 16*n)).bit_length()+1)
    v = 2*((2*r+2*r*(2*r*b)).bit_length()+1)
    lengths = [1+routing*(2*u+1), 8*n*u, max(2*r*(2*r*b), 2*n*b), 2*r*v,
               (L+1)*(3+3*a), (s+L)*b, (L+1)*(2+3*a+2*b), s*wide]
    slab = Slab(lengths, 11, 13, rng, stats)
    inputs, modulus = sum(rows, []), 1
    for q in reversed(qs):
        result, adj = play(slab, code, b, q, [x % q for x in inputs]+[0]*(size-s), s, range(s))
        assert result == total % q and adj == [x % q for x in grad]
        inverse = pow(modulus, -1, q)
        for i, g in enumerate(adj):
            assert g*inputs[i] % q == pins[i] % q
            old = slab.word(7, i, wide)
            assert old < modulus
            slab.word(7, i, wide, old+modulus*((g*inputs[i]+radius-old)*inverse % q))
        slab.audit({7: (s, s)}, {7: wide})
        modulus *= q
    assert modulus > 2*radius
    assert [slab.word(7, i, wide)-radius for i in range(s)] == pins
    slab.audit({7: (s, 0)}, {7: wide})
    stats.update(primes=len(qs), answer=total, recovered=s, instructions=L,
                 registers=size, calls=aux['calls'], residue_width=b)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    rng = Random(182559)
    for test in (small, signed):
        counts = Counter()
        # Memoize the pure ripple adder across repeated absolute addresses.
        # Every call still returns and incurs its original model charge.
        with patch.object(reserve, 'adc', lru_cache(maxsize=524288)(reserve.adc)):
            test(rng, counts)
        print(test.__name__, *(f'{k}={counts[k]}' for k in sorted(counts)), flush=True)
