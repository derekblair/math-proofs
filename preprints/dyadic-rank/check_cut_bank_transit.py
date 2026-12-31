"""Replay a packed field image inside a signed source and retire it in place.

The two unaligned bit streams model the actual record formats. Host storage
for the field generator, comparison oracle and final evaluator is separate.
The adder uses simultaneous carry propagation on three disjoint fields.
Run with python3 -B and assertions enabled.
"""
from collections import Counter
from itertools import product
from math import factorial
from random import Random

from check_archive import c
from check_bias_readback import adc
from check_cut_bank_choices import machine, counts, UP, DOWN
from check_cut_bank_moment import net, coefficients, records
from check_cut_bank_sink import unit
from check_cut_build import Tape
from check_cut_padding import padded
from check_cut_quotient import reference
from check_cut_source import encode


class Stream:
    """Records start at bit zero. A partial byte shares its high end with dirt."""
    def __init__(self, data, width, count):
        self.data, self.width, self.limit = data, width, count
        self.mask = (1 << width)-1
        self.n = 0
        assert width*count+8 <= 8*len(data)

    def push(self, z):
        assert 0 <= z <= self.mask and self.n < self.limit
        i, s = divmod(self.n*self.width, 8)
        j, t = divmod((self.n+1)*self.width, 8)
        value = (z << s) | (self.data[i] & ((1 << s)-1))
        if t:
            value |= (self.data[j] >> t) << (8*(j-i)+t)
            j += 1
        self.data[i:j] = value.to_bytes(j-i, 'little')
        self.n += 1

    def read(self, i):
        assert 0 <= i < self.n
        start, s = divmod(i*self.width, 8)
        end = start+((s+self.width+7) >> 3)
        return (int.from_bytes(self.data[start:end], 'little') >> s) & self.mask

    def check_tail(self):
        j, t = divmod(self.n*self.width, 8)
        assert self.data[j] >> t == 0xa5 >> t and self.data.count(0xa5, j+1) == len(self.data)-j-1


def dirty(cap):
    return bytearray(b'\xa5')*((cap+7)//8+2)


def relocate(src, a, dst, w, sites, shift, B):
    """Read only the packed stream. One address addition also sets the carry in."""
    base, fee = adc(w, sites, shift, 1)
    assert base < 1 << w and a <= w
    low = (1 << a)-1
    repeats = (1 << (2*w)) | (1 << w) | 1
    carry_out = repeats << w
    inc = repeats*base
    h = src.n.bit_length()
    for i in range(src.n):
        z = src.read(i)
        tag = z >> (3*a)
        fee += unit(B, src.n, src.width)+h+3*w+5
        if tag == 5:
            assert i+1 == src.n and z == 5 << (3*a)
            return fee
        assert tag < 5
        work = ((z >> (2*a) & low) << (2*w)) | ((z >> a & low) << w) | (z & low)
        carry = inc
        while carry:
            work, carry = work ^ carry, (work & carry) << 1
            assert not carry & carry_out
        dst.push((tag << (3*w)) | work)
    raise AssertionError('unterminated callee')


def boundaries():
    stats = Counter()
    for a in range(9):
        size = 1 << a
        hi = size-1
        names = sorted({0, hi, hi//2, size//2})
        code = [('const', j, x, None) for j in names for x in (0, 1, -1)]
        code += list(product(('add', 'mul'), names, names, names))
        for ops in ([], code):
            r = len(ops)+1
            src = Stream(dirty(r*(3+3*a)), 3+3*a, r)
            for op in ops:
                src.push(encode(a, op))
            src.push(5 << (3*a))
            for shift in (0, 1, size, 2*size-1):
                sites = size-1
                base = sites+shift+1
                w = c(base+2*size+1)
                dst = Stream(dirty((r+2)*(3+3*w)), 3+3*w, r+2)
                dst.push(17)
                B = (r*src.width).bit_length()
                fee = relocate(src, a, dst, w, sites, shift, B)
                assert fee == w+r*(unit(B, r, src.width)+r.bit_length()+3*w+5)
                assert dst.n == r and dst.read(0) == 17
                for i, (op, j, x, y) in enumerate(ops, 1):
                    fields = (j, j, j) if y is None else (j, x, y)
                    d, l, u = (adc(w, base, v)[0] for v in fields)
                    tag = {0: 0, 1: 1, -1: 2}[x] if y is None else 3+(op == 'mul')
                    assert dst.read(i) == tag*2**(3*w)+d*2**(2*w)+l*2**w+u
                src.check_tail()
                dst.check_tail()
                stats.update(scans=1, empty=not ops, zero_width=a == 0, gates=len(ops))
    print('boundaries', dict(stats), flush=True)


def stage(source, data, w, b, q):
    """Retire the local program. All addresses survive the change of tag width."""
    dst = Stream(data, 2+3*w+2*b, source.n)
    mask = (1 << (3*w))-1
    for i in range(source.n):
        z = source.read(i)
        tag = z >> (3*w)
        if tag == 5:
            assert i+1 == source.n and not z & mask
            dst.push(3 << (3*w+2*b))
            dst.check_tail()
            return dst
        cmd, literal = ((0, (0, 1, q-1)[tag]) if tag < 3 else (tag-2, 0))
        dst.push((((cmd << (3*w)) | (z & mask)) << (2*b)) | (literal << b))
    raise AssertionError('unterminated caller')


def recover(frames, w, b, q, extent):
    """Decode the newly overwritten bank alone into the destructive evaluator."""
    tape = Tape()
    for i in range(frames.n):
        z, second = divmod(frames.read(i), 1 << b)
        z, first = divmod(z, 1 << b)
        z, y = divmod(z, 1 << w)
        z, x = divmod(z, 1 << w)
        cmd, j = divmod(z, 1 << w)
        assert second == 0 and max(x, y, j) < extent
        if cmd == 3:
            assert i+1 == frames.n and j == x == y == first == 0
            return tape
        assert x == j
        if cmd:
            assert first == 0
            tape.put(cmd, j, y)
        else:
            assert y == j and first in (0, 1, q-1)
            tape.put(0, j, first if first < 2 else -1)
    raise AssertionError('unstaged stop')


def signed():
    n, p, q, b = 5, 3, 3, 2
    aux, stats, rng = Counter(), Counter(), Random(182108)
    raw = [[y for y in range(n) if y != x] for x in range(n)]
    raw[1].extend([0, 3])
    order = [4, 1, 0, 3, 2]
    ext, anchor = padded(raw, order, p, aux)
    callee = net.build(ext, order+[n+x for x in order], p, q, coefficients(), aux)
    r = len(callee.ops)+1
    s, f = (p+2)*n, factorial(p)
    D = 2*s+r-2
    scratch = 2*D+3*2**p
    for j in range(1, p+1):
        scratch = j*scratch+2
    E, merges, *_ = counts(p, n)
    length = f*(D+r+1)+n*(f*(2+p)+2*merges)+E+3*(E+1-f)
    L = max(scratch, length)
    J = L//f
    assert D+r+1 <= J
    a, w = c(D), c(s+scratch)
    cache_bits = (J+1)*(3+3*c(2*s+J))
    stage_bits = (L+1)*(2+3*c(s+L)+2*b)
    assert cache_bits <= stage_bits
    data = dirty(stage_bits)
    local = Stream(data, 3+3*a, J+1)
    for gate in records(callee):
        local.push(encode(a, gate))
    local.push(5 << (3*a))
    assert local.n == r
    local.check_tail()
    out = Stream(dirty((L+1)*(3+3*c(s+L))), 3+3*w, L+1)
    print('layout', dict(local=r, D=D, scratch=scratch, length=length, L=L, J=J,
                         a=a, w=w, cache=cache_bits, staging=stage_bits), flush=True)

    def invoke(space, k):
        for i in range(2*s):
            role, x = divmod(i, 2*n)
            j = s+1+i
            if role >= k+2:
                yield 'const', j, int(x == anchor), None
            elif x >= n:
                yield 'const', j, 0, None
            elif role < 2:
                yield 'const', j, 1, None
                yield 'mul', j, j, n*role+x
            else:
                yield from space.emit(role-2, n, x, j)
        yield 'body',

    offset = paid = 0
    for event in machine(p, s, rng, stats, invoke, n):
        if event in (UP, DOWN):
            offset += 1 if event == UP else -1
            assert 0 <= offset <= 2*p
        elif event == ('body',):
            origin = s+offset+1
            for i in range(2*s, D):
                out.push((origin+i)*((1 << (2*w))+(1 << w)+1))
            start = out.n
            paid += relocate(local, a, out, w, s, offset, cache_bits.bit_length())
            assert out.n == start+r-1
            # Compare every raw record with direct renaming of the generator's labels.
            for i, (op, j, x) in enumerate(zip(callee.ops, callee.dst, callee.src, strict=True)):
                tag = op+2 if op else (x if x >= 0 else 2)
                want = origin+j
                assert out.read(start+i) == (((tag << w | want) << w | want) << w |
                                             (origin+x if op else want))
            out.push(encode(w, ('const', origin-1, 1, None)))
            out.push(encode(w, ('mul', origin-1, origin-1, origin+2*s)))
        else:
            op, j, x, y = event
            if y is not None:
                x += offset if x >= s else 0
                y += offset if y >= s else 0
            out.push(encode(w, (op, j+offset, x, y)))
    assert offset == 0 and stats['calls'] == f and out.n == length
    out.push(5 << (3*w))
    out.check_tail()
    local.check_tail()
    B = cache_bits.bit_length()
    assert paid == f*(w+r*(unit(B, r, local.width)+r.bit_length()+3*w+5))
    reserve = L*(unit(B, J, 3+3*c(2*s+J))+J.bit_length()+4*c(s+L)+5)
    assert paid <= reserve
    print('transit', dict(scans=f, reads=r*f, moved=(r-1)*f, fee=paid, reserve=reserve,
                          source_words=out.n), flush=True)
    frames = stage(out, data, w, b, q)
    assert frames.data is local.data and frames.n*frames.width >= local.n*local.width
    tape = recover(frames, w, b, q, s+scratch)
    assert len(tape.ops) == length
    rows = [[1, -1, 1, 0, 1], [-1, 1, -1, 1, 1], [1, -1, 0, 1, 1],
            [1, -1, -1, 1, 1], [-1, 1, 1, 1, -1]]
    totals = []
    for sample in (rows, [[rng.randint(-3, 3) for _ in row] for row in rows], [[0]*n]+rows[1:]):
        total, grad, pins = reference(raw, sample, aux)
        z, adj = tape.run(sum(sample, []), q)
        assert z == total % q and adj == [g % q for g in grad]
        assert [x*y % q for x, y in zip(sum(sample, []), adj, strict=True)] == [v % q for v in pins]
        totals.append(total)
    print('recovered', dict(frames=frames.n, totals=totals, derivatives=s*len(totals),
                            pins=s*len(totals)), flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    boundaries()
    signed()
