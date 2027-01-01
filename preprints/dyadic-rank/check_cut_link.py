"""Check carry-preserving relocation and the recursive signed caller with python3 -B.

The independent pair-enumeration fixture writes through an input. This
tests the linker and private file, not the rank-48 producer. The fee is
for private address calculation, separate from instruction counts.
"""
from collections import Counter
from itertools import permutations, product
from math import factorial
from random import Random

from check_archive import c
from check_bias_readback import adc
from check_cut_build import Tape
from check_cut_number import Layout
from check_cut_odd import screen, write
from check_cut_padding import independent, padded
from check_cut_quotient import reference


def target(u, j):
    label, fee = u.label(u.names[j])
    word, extra = adc(u.a, label, 0, 1)
    assert word == j+1 <= u.size and fee+extra == u.address+2*u.a+1
    return word, fee+extra


def link(u, src, stats):
    """Relocate once. A binary gate names its overwritten operand twice."""
    fee = reads = 0

    def port(j):
        nonlocal fee, reads
        x, cost = target(u, j)
        fee += cost
        reads += 1
        stats['carries'] += x == u.base
        return x

    code = []
    for op, j, a in zip(src.ops, src.dst, src.src, strict=True):
        dst = port(j)
        if op:
            left, a = port(j), port(a)
            assert left == dst
        code.append((op, dst, a))
    code.extend(((0, 0, 1), (2, 0, port(u.s))))
    L = max(len(src.ops), u.k+1)
    label = u.address+c(u.s+L)+1
    assert reads == len(src.ops)+2*sum(bool(op) for op in src.ops)+1
    assert fee == reads*(u.address+2*u.a+1) <= (3*L+1)*(2*label)
    stats.update(links=1, addresses=reads, cells=fee)
    return tuple(code), L


def boundaries():
    stats = Counter()
    for n, p, width, delta in product(range(7), (3, 4), range(9), (-1, 0, 1)):
        k = (1 << width)+delta-(p+2)*n-1
        if k < 0:
            continue
        u = Layout(n, p, k)
        ids = [target(u, j)[0] for j in range(u.size)]
        assert ids == list(range(1, u.size+1))
        assert (ids[-1] == u.base) == (u.size & (u.size-1) == 0)
        stats.update(layouts=1, registers=u.size, full=u.size == u.base, zero_width=u.a == 0)
    # An empty input with one scratch slot has address width zero.
    u, src = Layout(0, 3, 0), Tape()
    src.put(0, 0, -1)
    src.put(2, 0, 0)
    suffix, _ = link(u, src, stats)
    out = Tape()
    for gate in suffix:
        out.put(*gate)
    assert out.run([], 3) == (1, []) and stats['carries'] == 5 and stats['zero_width']
    print('Private address boundaries', dict(stats))


def compile_caller(ext, anchor, p, stats, src=None):
    n = len(ext)//2
    out = Tape()
    if not n:
        out.put(0, 0, 0)
        stats['empty'] += 1
        return out
    base = (p+2)*n
    if src is None:
        src = independent(ext, p)
        # Force a live round trip through the last address of a full file.
        last = (1 << c(max(src.dst)+2))-1
        src.put(0, last, 1)
        src.put(2, last, 2*base)
        src.put(0, 2*base, 1)
        src.put(2, 2*base, last)
        src.put(0, 0, -1)  # Clobber a private input even if no pair had a middle.
        u = Layout(2*n, p, last-2*base)
        assert u.size == u.base and 0 in src.dst
    else:
        # An interval program reserves one answer slot below the whole net.
        u = Layout(2*n, p, len(src.ops)-2)
        assert 2*base <= min(src.dst) <= max(src.dst) < u.size
    before = stats['links']
    suffix, L = link(u, src, stats)
    h, multiplier = 2, 1
    for i in range(p):
        h, multiplier = 2*h+1, (i+1)*multiplier+i+4
    charge = (u.s+L)*(h+2)+h+L+2
    calls = 0

    def invoke(done, j):
        nonlocal calls
        calls += 1
        start = len(out.ops)
        for a in range(u.size):
            role, x = divmod(a, 2*n)
            if role >= p+2:
                f = ('const', 0)
            elif role >= len(done)+2:
                f = ('const', int(x == anchor))
            elif x >= n:
                f = ('const', 0)
            else:
                f = ('leaf', role*n+x) if role < 2 else done[role-2][x]
            out.emit(f, j+a+1)
        assert len(out.ops)-start == u.size+n*(2+3*p-2*len(done))
        for op, dst, a in suffix:
            out.put(op, j+dst, j+a if op else a)
        width = 2*u.size+h+1
        assert max(width, len(out.ops)-start) <= charge
        return width

    # Record every right operand of recursive addition. Independently
    # replay the local address increments against the absolute layout.
    shifts = []

    def build(rows, done, j):
        if not rows:
            return invoke(done, j)
        head, *tail = rows
        width = build(tail, done+[head], j)
        start = len(out.ops)
        out.put(0, j+1, 0)
        rest = 1
        for i in reversed(range(len(tail))):
            merged = [('mul', x, y) for x, y in zip(head, tail[i], strict=True)]
            child = len(out.ops)
            size = build(tail[:i]+[merged]+tail[i+1:], done, j+2)
            shifts.append((child, len(out.ops), j+2, size))
            rest += size
            out.put(1, j+1, j+2)
        out.put(0, j+2, -1)
        out.put(2, j+1, j+2)
        shifts.append((start, len(out.ops), j+1, rest+1))
        out.put(1, j, j+1)
        return width+rest+1

    rows = [[('leaf', i*n+x) for x in range(n)] for i in range(2, p+2)]
    width = build(rows, [], base)
    assert stats['links'] == before+1 and calls == factorial(p)
    assert base <= min(out.dst) <= max(out.dst) < base+width
    assert max(width, len(out.ops)) <= (charge+1)*multiplier
    depth = [0]*len(out.ops)
    actual = fee = 0
    for start, stop, j, size in shifts:
        bits = c(size)
        fee += (stop-start)*3*(bits+1)
        for i in range(start, stop):
            depth[i] += 1
            dst = out.dst[i]
            for addr in ((dst, dst, out.src[i]) if out.ops[i] else (dst,)):
                actual += 1
                if addr >= base:
                    assert 0 <= addr-j < size
                    bumped, cells = adc(bits, addr-j, 0, 1)
                    assert j-1+bumped == addr
                    actual += cells
    assert max(depth) <= 2*p
    assert actual <= fee <= len(out.ops)*2*p*3*(c(width)+1)
    stats.update(calls=calls, gates=len(out.ops), shifted=sum(depth),
                 shift_cells=actual, shift_reserve=fee)
    stats['peak_depth'] = max(stats['peak_depth'], max(depth))
    return out


def check(raw, p, rows, stats, rng, signed=False):
    n = len(raw)
    order = rng.sample(range(1, n), n-1) if n else []
    if n:
        order.insert(n//2, 0)
    ext, anchor = padded(raw, order, p, stats)
    inputs = sum(rows, [])
    total, grad, pins = reference(raw, rows, stats)
    radius = n**(p+2)
    qs = screen(c(2*radius+1))[0] if signed else (17,)
    modulus, slots = 1, [0]*len(pins)
    for q in qs:
        tape = compile_caller(ext, anchor, p, stats)
        value, adj = tape.run(inputs, q)
        assert value == total % q and adj == [g % q for g in grad]
        stats.update(sweeps=1, derivatives=len(adj), at_zero=sum(
            x == 0 and g != 0 for x, g in zip(inputs, adj, strict=True)))
        if signed:
            inv = pow(modulus, -1, q)
            for i, g in enumerate(adj):
                slots[i] += modulus*((inputs[i]*g+radius-slots[i])*inv % q)
            modulus *= q
            assert slots == [(x+radius) % modulus for x in pins]
    if signed:
        assert total and min(pins) < 0 and modulus > 2*radius
        assert any(x == 0 and g != 0 for x, g in zip(inputs, grad, strict=True))
        write(rng, 13, radius.bit_length(), [x-radius for x in slots], pins)
        print('Signed caller', dict(stats, p=p, total=total, primes=len(qs), radius=radius))


def main():
    boundaries()
    rng, stats = Random(182991), Counter()
    for p in (3, 4):
        for n in range(4):
            arcs = list(permutations(range(n), 2))
            for mask in range(1 << len(arcs)):
                raw = [[y for i, (a, y) in enumerate(arcs) if a == x and mask >> i & 1]
                       for x in range(n)]
                rows = [[rng.randint(-1, 1) for _ in raw] for _ in range(p+2)]
                check(raw, p, rows, stats, rng)
    print('All loopless directed supports through order three', dict(stats))
    for p in (3, 4):
        n = p+2
        raw = [[y for y in range(n) if y != x] for x in range(n)]
        raw[1].remove(0)
        raw[0].extend([1, 1, 2])
        rows = [[1]*n for _ in range(p+2)]
        rows[0] = [0]+[-1]*(n-1)
        rows[1][1] = -1
        check(raw, p, rows, Counter(), rng, signed=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
