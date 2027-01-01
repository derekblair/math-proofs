"""Run with python3 -B. Reserve eight spans on a dirty fixed-capacity slab.

Count reservation and clearing, then separately test word access. The signed example
uses a small pair program generated from the retrieved rows. The transform
checks run in the same slab but the pair program uses no factorization.
"""
from collections import Counter
from itertools import product
from random import Random

from check_bias_readback import adc
from check_cut_bank_paths import Paths, reopen
from check_cut_file import File
from check_cut_guard import Registers
from check_cut_hit_bank import Banks
from check_cut_odd import screen
from check_cut_panel_words import route
from check_cut_quotient import reference
from check_cut_records import Slice, dirty, lower, rise
from check_cut_source import save, scan
from check_cut_synth import compile_pairs
from check_cut_word_pivot import Words


def install(data, base, widths):
    """Only the low A bits of a valid tagged word may enter an adder."""
    a, cap = len(data).bit_length(), len(data)
    radix = 1 << a

    def tag(x):
        return x if x < radix else None

    pos, spans, fee = tag(base), [], 1
    for w in widths:
        word = tag(w)
        raw, cost = adc(a, pos or 0, word or 0)
        nxt = tag(raw) if pos is not None and word is not None else None
        spans.append((pos, nxt))
        pos = nxt
        fee += cost+3*(a+1)+4
    cmp, cost = adc(a, cap, radix-1-(pos or 0), 1)
    fee += cost+2
    if pos is None or cmp < radix:
        return None, fee, 'overflow' if pos is None else 'short'

    size, cost = adc(a, pos, radix-1-base, 1)
    assert size >= radix
    top, seed = adc(a, size-radix, radix-1)
    fee += cost+seed
    cursor = base
    while top >= radix:
        data[cursor] = 0
        cursor, step = adc(a, cursor, 1)
        top, retreat = adc(a, top-radix, radix-1)
        fee += a+2+step+retreat+1
    assert cursor == pos
    return spans, fee+1, 'ok'


def check(data, base, widths, stats):
    """The oracle knows the integer total and may inspect all the bits."""
    assert len(widths) == 8
    old = bytes(data)
    spans, fee, result = install(data, base, widths)
    cap, h = len(data), sum(widths)
    a, end = cap.bit_length(), base+h
    guard = 8*(4*a+7)+a+3
    stats.update(requests=1, fee=fee)
    stats[result] += 1
    if end > cap:
        assert spans is None and old == data and fee == guard
        assert (result == 'overflow') == (end >= 1 << a)
        return None
    assert result == 'ok'
    assert fee == guard+2*a+h*(3*a+3)+1
    assert data == old[:base]+bytes(h)+old[end:]
    assert spans == [(base+sum(widths[:i]), base+sum(widths[:i+1])) for i in range(8)]
    assert all(r <= x for i, (_, r) in enumerate(spans) for x, _ in spans[i+1:])
    stats.update(cleared=h, exact=end == cap, empty=not h, zero_width=not a)
    return [memoryview(data)[l:r] for l, r in spans]


def census(rng, stats):
    for widths in product(range(3), repeat=8):
        h = sum(widths)
        base = h % 4
        data = dirty(rng, base+h)
        banks = check(data, base, widths, stats)
        for i, bank in enumerate(banks):
            assert bank.obj is data
            bank[:] = bytes([i % 2])*len(bank)
        assert data[base:] == b''.join(bytes([i % 2])*w for i, w in enumerate(widths))
        check(data, base+1, widths, stats)
        check(data, base, widths[::-1], stats)
    # Try a too-wide individual request, an overflowing sum, an end above
    # capacity that still fits the word and an interval with unused tail.
    for j in range(1, 12):
        for cap in (2**j-1, 2**j, 2**j+1):
            data = dirty(rng, cap)
            for i in range(8):
                for need in (0, max(cap-2, 0), cap-1, cap, 1 << cap.bit_length()):
                    check(data, 1, [0]*i+[need]+[0]*(7-i), stats)
            check(data, 1 << cap.bit_length(), [0]*8, stats)
    assert all(stats[k] for k in ('zero_width', 'empty', 'exact', 'overflow', 'short'))


def signed(rng, stats):
    raw = [[2, 3, 4, 2], [], [1, 1], [1], [1]]
    n, p = len(raw), 3
    w = [[1]*n, [-1]*n, [0, 1, -2, 1, 1], [1, 0, 0, 2, 1], [1, 1, 2, -1, 1]]
    total, grad, pins = reference(raw, w, stats)
    inputs, s, radius = sum(w, []), (p+2)*n, (2*n)**(p+2)
    primes, b, _ = screen((2*radius).bit_length())
    ledger = Counter()
    panels = list(route(raw, list(range(n)), ledger))
    limit = ledger['route_limit']
    tree = Paths(n, 2*limit, 8*n, rng)
    tree.end, tree.limit = 1+limit*tree.stride, 4*n*tree.A
    matrix = Banks(primes[0], b, 0, 0, 2*n, 0, Counter())
    ref_code, k, _ = compile_pairs(raw, p)
    size, m = s+k+1, len(ref_code)+1
    a, wide = (size-1).bit_length(), b*len(primes)+1
    sizes = [tree.end, tree.limit, len(matrix.mat), len(matrix.buf),
             m*(3+3*a), size*b, m*(2+3*a+2*b), s*wide]
    base = 13
    data = dirty(rng, base+sum(sizes)+7)
    before = bytes(data)
    assert check(data, base+8, sizes, stats) is None
    spans = check(data, base, sizes, stats)
    assert all(bank.obj is data for bank in spans)
    tree.data, tree.roots, matrix.mat, matrix.buf, source, regs, frames, answers = spans
    tree.old = bytes(tree.data), bytes(tree.roots)
    roots = [tree.panel([sorted(set(row)) for row in raw], left, right)
             for left, right in panels]
    tree.audit()
    cursor = 0
    for root in roots:
        _, cursor = tree.transfer(cursor, root)
    frozen = bytes(tree.data), bytes(tree.roots)
    src = File(source, 0, len(source).bit_length(), m, 3+3*a)
    reg = Registers(regs, 0, len(regs).bit_length(), size, b)
    recovery = File(answers, 0, len(answers).bit_length(), s, wide)
    modulus = 1
    for q in reversed(primes):
        matrix.word = Words(q, b)
        lifted = [set() for _ in raw]
        for (left, right), root in reopen(tree, panels, stats).items():
            rows = []
            for x in left:
                row = set(tree.keys(root, x, stats))
                assert row == set(raw[x]).intersection(right)
                lifted[x].update(row)
                rows.append(row)
            matrix.run(rows)
        code, high, _ = compile_pairs(list(map(sorted, lifted)), p)
        assert high == k and code == ref_code
        if modulus == 1:
            save(src, a, code)
            saved = bytes(source)
        dst = Slice(frames, 0, len(frames).bit_length(), m, a, b)
        scan(src, dst, q)
        reg.seed([v % q for v in inputs]+[0]*(k+1))
        pos, _ = rise(dst, q, reg, 0, m)
        assert pos == m-1 and reg[s] == total % q
        reg.seed([int(i == s) for i in range(size)])
        lower(dst, q, reg, pos, m+1)
        assert reg.view()[:s] == [v % q for v in grad]
        inverse = pow(modulus, -1, q)
        for i in range(s):
            old = recovery.read(i)
            assert old < modulus
            recovery.put(i, old+modulus*((reg[i]*inputs[i]+radius-old)*inverse % q))
        modulus *= q
        assert source == saved and (tree.data, tree.roots) == frozen
        assert data[:base] == before[:base] and data[-7:] == before[-7:]
    assert modulus > 2*radius and [v-radius for v in recovery.view()] == pins
    assert all(any(bank) for bank in spans)
    stats.update(scans=matrix.stats['scans'], total=total, primes=len(primes),
                 instructions=len(ref_code), slab=len(data), active=len(spans))
    # The new layout occupies the same interval, with completely different boundaries.
    check(data, base, sizes[::-1], stats)
    assert data == before[:base]+bytes(sum(sizes))+before[-7:]


def absolute(data, spans, i, j, w, value):
    """Count down the bank index, add the local offset and transfer one word."""
    a, h = len(data).bit_length(), len(spans).bit_length()
    fee, key = 0, i
    for base, stop in spans:
        nxt, cells = adc(h, key, (1 << h)-1)
        fee += cells+2
        if nxt < 1 << h:
            break
        key = nxt-(1 << h)
    else:
        raise AssertionError('Invalid bank index')
    pos, cells = adc(a, base, j)
    fee += a+1+cells
    assert base <= pos <= pos+w <= stop
    result = 0
    for bit in range(w):
        if value is None:
            result |= data[pos] << bit
        else:
            data[pos] = value >> bit & 1
        pos, cells = adc(a, pos, 1)
        fee += a+1+cells
    assert fee == (i+1)*(h+2)+2*a+1+w*(2*a+1)
    return result, fee


def adaptive(rng, stats):
    """Each read feeds the next bank selector and the next write."""
    for width in range(18):
        for base in (0, 1, 13):
            widths = [rng.randrange(width+1) for _ in range(8)]
            cap = base+sum(widths)+width % 3
            data = dirty(rng, cap)
            old = bytes(data)
            spans, setup, ok = install(data, base, widths)
            assert ok == 'ok'
            local = [bytearray(n) for n in widths]
            prev = 0
            for step in range(256):
                i = (step+prev) % 8
                w = rng.randrange(widths[i]+1)
                j = rng.randrange(widths[i]-w+1)
                read = rng.randrange(2)
                value = None if read else (step+prev) % (1 << w)
                result, fee = absolute(data, spans, i, j, w, value)
                if read:
                    prev = sum(bit << t for t, bit in enumerate(local[i][j:j+w]))
                    assert result == prev
                else:
                    local[i][j:j+w] = bytes(value >> t & 1 for t in range(w))
                assert data == old[:base]+b''.join(local)+old[base+sum(widths):]
                stats.update(access=fee, reads=read, writes=1-read, bits=w, empty=w == 0,
                             last=i == 7, end=j+w == widths[i], dependent=prev > 0)
            stats.update(traces=1, setup=setup)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    rng = Random(182547)
    for test in (census, signed, adaptive):
        counts = Counter()
        test(rng, counts)
        print(test.__name__, ' '.join(f'{k}={counts[k]}' for k in sorted(counts)), flush=True)
