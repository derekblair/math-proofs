"""Check the quotient guard and a packed round trip. Run with python3 -B.

The guard counts ripple columns only. A passing host writes one compact
source. Each prime scans that source into a reusable frame slice, runs
both sweeps on a register slice and contributes to the shifted CRT.
"""
from collections import Counter
from random import Random

from check_archive import c
from check_bias_readback import adc
from check_cut_dispatch import deliver
from check_cut_file import File
from check_cut_odd import allowance, screen
from check_cut_quotient import bipartite, classes, compile_quotient, reference
from check_cut_records import Slice, dirty, lower, rise
from check_cut_source import save, scan
from check_cut_synth import factor
from check_stored_jet import hosts


def guard(raw, cap, stats):
    n = len(raw)
    w = (n+n**3+cap).bit_length()
    out = [set(row) for row in raw]
    inc = [set() for _ in raw]
    for x, row in enumerate(out):
        for y in row:
            inc[y].add(x)
    left, right = set(classes(out)[0]), set(classes(inc)[0])
    columns = volume = total = 0

    def plus(x, y, carry=0):
        nonlocal columns
        z, cost = adc(w, x, y, carry)
        columns += cost
        return z

    def tally(row):
        nonlocal volume
        count = 0
        for _ in row:
            count = plus(count, 0, 1)
            volume += 1
        return count

    for a in reversed(range(n)):
        u, v = tally(inc[a] & left), tally(out[a] & right)
        z = 0
        for bit in reversed(range(w)):
            z = plus(z, z)
            z = plus(z, u if v >> bit & 1 else 0)
        assert z == u*v
        total = plus(total, z)
    over = plus(cap, (1 << w)-1-total, 1) >> w == 0
    H = sum(len(inc[a] & left)*len(out[a] & right) for a in range(n))
    assert H == total and over == (cap < H)
    assert volume <= 2*sum(map(len, raw))
    assert columns == volume*w+n*(2*w*w+w)+w
    stats.update(guards=1, rejected=over, equal=cap == H, zero_width=w == 0,
                 columns=columns)
    return H, over


class Registers(File):
    """Route the indexed operations of rise and lower through bit ports."""
    __getitem__ = File.read
    __setitem__ = File.put

    def __len__(self):
        return self.size


def profile(raw, rng, stats):
    n, p = len(raw), 3
    cap = max(n+1, sum(map(len, raw)))
    H, over = guard(raw, cap, stats)
    assert not over
    code, k, _, visits = compile_quotient(raw, p, stats)
    assert visits == H and len(code) <= cap*(8+4*(factor(p, 2)+7))
    replay(raw, p, code, k, rng, stats)


def replay(raw, p, code, k, rng, stats):
    """Independently check a selected program from the source image onward."""
    n = len(raw)
    rows = [[1]*n, [(-1)**i for i in range(n)]]+[[1]*n]*p
    total, grad, pins = reference(raw, rows, stats)
    inputs, s, radius = sum(rows, []), len(pins), n**(p+2)
    qs, b, _ = screen((2*radius).bit_length())
    size, m = s+k+1, len(code)+1
    a = c(size)
    image = dirty(rng, m*(3+3*a)+11)
    src = File(image, 3, len(image).bit_length(), m, 3+3*a)
    save(src, a, code)
    before = image[:]
    frames = dirty(rng, m*(2+3*a+2*b)+19)
    data = dirty(rng, size*b+13)
    reg = Registers(data, 7, len(data).bit_length(), size, b)
    old, original = frames[:], data[:]
    slots, modulus = [0]*s, 1
    for q in reversed(qs):
        dst = Slice(frames, 5, len(frames).bit_length(), m, a, b)
        scan(src, dst, q)
        reg.seed([x % q for x in inputs]+[0]*(k+1))
        pos, _ = rise(dst, q, reg, 0, m)
        assert pos+1 == m and reg[s] == total % q
        reg.seed([int(i == s) for i in range(size)])
        lower(dst, q, reg, pos, m+1)
        assert reg.view()[:s] == [g % q for g in grad]
        assert image == before and frames[:5] == old[:5] and frames[dst.end:] == old[dst.end:]
        assert data[:7] == original[:7] and data[reg.end:] == original[reg.end:]
        inverse = pow(modulus, -1, q)
        for i in range(s):
            slots[i] += modulus*((inputs[i]*reg[i]+radius-slots[i])*inverse % q)
        modulus *= q
    assert src.reads == m*len(qs) and src.writes == m and modulus > 2*radius
    deliver(slots, pins, n, p, radius, b*len(qs)+1, 9, rng, stats)
    stats.update(primes=len(qs), executed=len(qs)*len(code), source_words=m,
                 source_reads=src.reads, source_bits=src.probes)


def main():
    rng, stats = Random(182950), Counter()
    complete = [[y for y in range(64) if x != y] for x in range(64)]
    gap = bipartite([(3, 96)])
    for raw in [*hosts(rng), complete, gap]:
        H, _ = guard(raw, 0, stats)
        for cap in {max(0, H-1), H, H+1}:
            assert guard(raw, cap, stats) == (H, cap < H)
    for raw, r, expected in ((complete, 1, 64*63**2), (gap, 2, 99)):
        Q, _ = allowance(len(raw), sum(map(len, raw)), r, 3, 4)
        assert guard(raw, Q, stats) == (expected, r == 1)
        print("Order, rank bound, cap, expansion", (len(raw), r, Q, expected))
    print("Guard boundary cases", dict(stats))
    stats.clear()
    for raw in ([], [[3, 1, 3, 2], [4, 5], [5, 4, 4], [4, 5], [], [1, 2, 3]],
                [[1, 2, 3], [4, 6], [4, 6], [4, 6], [5], [1, 2, 3], []],
                bipartite([(3, 4)])):
        profile(raw, rng, stats)
    assert all(stats[key] for key in ('negative', 'reduced', 'repeated', 'asymmetric'))
    print("Guard to packed source and signed queries", dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
