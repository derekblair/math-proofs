"""Acquire an unpadded bank with no occurrence count. Run with python3 -B.

The observer uses integer slicing. The reader uses charged word operations,
the existing linked reader and its permutation bitmap. Bound generation and
the Python observer are outside the transfer and column counts.
"""
from collections import Counter
from random import Random

from check_bias_readback import adc
from check_cut_bank_edges import layout
from check_cut_bank_input import scan, validate, view
from check_cut_bank_linked import stream
from check_cut_quotient import packed, reference
from check_cut_synth import compile_pairs


class Meter:
    def __init__(self):
        self.cost = 0

    def add(self, b, x, y, carry=0):
        z, cost = adc(b, x, y, carry)
        self.cost += cost
        return z

    def sub(self, b, x, y):
        return self.add(b, x, (1 << b)-1-y, 1)-(1 << b)

    def mul(self, a, x, b, y):
        z = 0
        for j in reversed(range(b)):
            z = self.add(a, self.add(a, z, z), x if y >> j & 1 else 0)
        assert z < 1 << a
        return z

    def divide(self, b, x, d):
        q = r = 0
        for j in reversed(range(b)):
            r = 2*r+(x >> j & 1)
            t = self.add(b+1, r, (1 << (b+1))-d)
            q = 2*q+(t >> (b+1))
            if t >> (b+1):
                r = t-(1 << (b+1))
        assert (q, r) == divmod(x, d)
        return q, r

    def word(self, a, data, pos, w, value=None):
        result = 0
        assert 0 <= pos <= pos+w <= len(data) and pos+w < 1 << a
        for j in range(w):
            if value is None:
                result |= data[pos] << j
            else:
                data[pos] = value >> j & 1
            self.cost += a+1
            pos = self.add(a, pos, 1)
        return result

    def put(self, a, data, pos, w, value):
        assert 0 <= value < 1 << w
        self.word(a, data, pos, w, value)
        return self.add(a, pos, w)

    def fits(self, cap, size):
        a = cap.bit_length()
        valid = size < 1 << a
        ok = self.sub(a, cap, size if valid else 0) >= 0
        self.cost += 2
        return valid and ok


def packet_size(n, e):
    n, e = 2*n, e+2*n
    height = max(0, n-1).bit_length()
    level = (n+e)*(3*(height+1)+1)+n*(height+2)+3*n
    count = max(2*height*level, 8*n)
    addr = 2*((1+3*count).bit_length()+1)
    return max(1+height*(2*addr+1), (3*e+n+1)*n.bit_length())


def frame(b, n, p, h, length, meter):
    s = meter.mul(b, 2+p, b, n)
    v = meter.mul(b, s, b, h+1)
    if meter.sub(b, length, v) < 0:
        meter.cost += 1
        assert meter.cost == 4*b*b+b+1
        return None
    k, r = meter.divide(b, meter.sub(b, length, v), max(1, 2*n.bit_length()))
    short = meter.sub(b, k, n) < 0
    residue = meter.add(b, r, (1 << b)-1) >> b
    e = meter.sub(b, k, n) % (1 << b)
    meter.cost += 4
    assert meter.cost == 4*b*b+5*b+b*(b+1)+4
    return None if short or residue else (e, s, v)


def weights(b, h, limit, src, s, pos, meter):
    old = meter.cost
    ok = True
    for _ in range(s):
        pos = meter.sub(b, pos, h+1)
        x = meter.word(b, src, pos, h+1)
        large = meter.sub(h, limit, x >> 1) < 0
        nonzero = meter.add(h, x >> 1, (1 << h)-1) >> h
        ok &= not large and (bool(nonzero) or not (x & 1))
        meter.cost += 4+b+2
    meter.cost += 1
    assert pos == 0
    assert meter.cost-old == s*((h+1)*(2*b+1)+b+2*h+4+b+2)+1
    return ok


def acquire(b, n, e, src, data, meter):
    a, base, top = layout(n, e)
    w = n.bit_length()
    old = meter.cost
    rows = meter.add(a, n, 0, 1)
    k = meter.add(a, e, n)
    pair, stride = meter.add(a, w, w), meter.add(a, a, a, 1)
    first = meter.add(a, 1, meter.mul(a, rows, a, a))
    meter.add(a, first, meter.mul(a, k, a, pair))
    cell = meter.add(a, first, meter.mul(a, k, a, stride))
    assert (first, cell) == (base, top)
    c = pos = 0
    while rows:
        pos = meter.put(a, data, pos, a, 0)
        rows = meter.sub(a, rows, 1)
        meter.cost += 1
    meter.cost += 1
    pos = len(src)
    while k:
        pos = meter.sub(b, pos, w)
        y = meter.word(b, src, pos, w)
        pos = meter.sub(b, pos, w)
        x = meter.word(b, src, pos, w)
        high, valid = meter.sub(w, n, x) < 0, meter.sub(w, y, n) < 0
        lt, gt = meter.sub(w, x, y) < 0, meter.sub(w, y, x) < 0
        c = meter.add(a, c, 0, int(meter.sub(w, x, n) >= 0))
        meter.cost += 8+1
        if high or not valid or not (lt or gt):
            return 'pair'
        cell = meter.sub(a, cell, stride)
        i = meter.mul(a, a, w, x)
        tail = meter.word(a, data, i, a)
        z = meter.put(a, data, cell, a, y)
        z = meter.put(a, data, z, a, tail)
        meter.put(a, data, z, 1, 0)
        meter.put(a, data, i, a, cell)
        k = meter.sub(a, k, 1)
    assert cell == base and pos == len(src)-(e+n)*2*w
    lt, gt = meter.sub(a, c, n), meter.sub(a, n, c)
    meter.cost += 3
    field = lambda x: x*(2*a+1)+a
    insert = a+2*a*w+a*(2*a+1)+3*field(a)+field(1)
    pair = 2*(w*(2*b+1)+b)+5*w+a+8+insert+a+1
    assert meter.cost-old == (4*a+3*(2*a*a+a)+(n+1)*(field(a)+a+1)+1
                              +(e+n)*pair+2*a+3)
    return 'count' if lt < 0 or gt < 0 else 'ok'


def read(n, p, limit, src, data, packet, b, meter):
    h, w = limit.bit_length(), n.bit_length()
    f = frame(b, n, p, h, len(src), meter)
    if f is None:
        return 'frame'
    e, s, v = f
    meter.cost += 2
    if not weights(b, h, limit, src, s, v, meter):
        return 'weight'
    a, _, need = layout(n, e)
    packet_need = packet_size(n, e)
    m = meter.fits(len(data), need)
    d = meter.fits(len(packet), packet_need)
    meter.cost += 2
    if not m or not d:
        return 'short'
    reason = acquire(b, n, e, src, data, meter)
    meter.cost += 1
    if reason != 'ok':
        return reason
    links, stamp = stream(n, e, a, data, packet)
    meter.cost += links+stamp+1
    valid = meter.fits(len(packet), packet_need)
    assert valid
    mid, end = (n+e)*w, (2*n+e+1)*w
    bank = view(n, end, packet)
    order, pos = scan(bank, mid, n+1)
    assert pos == end
    ok, _ = validate(n, order, mid, bank)
    if not ok:
        return 'permutation'
    # Observation of the image, separate from the acquisition charge.
    graph, rows, pos = view(n, mid, packet), [], 0
    for _ in range(n):
        row, pos = scan(graph, pos, e+1)
        rows.append(row)
    assert pos == mid
    return rows, order, e


def oracle(n, p, limit, src):
    h, w = limit.bit_length(), n.bit_length()
    v = (p+2)*n*(h+1)
    k, r = divmod(len(src)-v, max(1, 2*w))
    if k < n or r:
        return 'frame'

    def word(j, d):
        return sum(x << i for i, x in enumerate(src[j:j+d]))

    if any(word(j, h+1) == 1 or word(j+1, h) > limit for j in range(0, v, h+1)):
        return 'weight'
    rows, order = [[] for _ in range(n)], []
    for t in range(k):
        j = v+2*t*w
        x, y = word(j, w), word(j+w, w)
        if x > n or y >= n or x == y:
            return 'pair'
        (order if x == n else rows[x]).append(y)
    if len(order) != n:
        return 'count'
    if sorted(order) != list(range(n)):
        return 'permutation'
    return rows, order, k-n


def test(n, p, limit, src, stats, shortage=None):
    h, w = limit.bit_length(), n.bit_length()
    v = (p+2)*n*(h+1)
    b = max(p+2, n, h+1, 2*w, v, len(src)).bit_length()
    e = max(0, (len(src)-v)//max(1, 2*w)-n)
    a, first, need = layout(n, e)
    data = bytearray([1])*(need-(shortage == 'cells'))
    packet = [1]*(packet_size(n, e)-(shortage == 'packet'))
    before = bytes(src)
    meter = Meter()
    result = read(n, p, limit, src, data, packet, b, meter)
    assert bytes(src) == before and data[first-1] == 1
    want = oracle(n, p, limit, src)
    assert result == ('short' if shortage else want)
    if result in ('short', 'frame', 'weight'):
        assert all(data) and all(packet)
    if result in ('count', 'pair'):
        assert all(packet)
    if not isinstance(result, str):
        # Complete price through the handoff to the permutation test.
        k = e+n
        frame_fee = 5*b*b+6*b+4
        weight_fee = (2+p)*n*((h+1)*(2*b+1)+2*b+2*h+6)+1
        guards = len(data).bit_length()+2*len(packet).bit_length()+12
        field = a*(2*a+1)+a
        links = (n+1)*(field+a+2)+k*2*(a+1+field)
        cursor = lambda words: w*(2*(words*w).bit_length()+2)+(words*w).bit_length()
        stamp = k*cursor(k)+(n+1)*cursor(k+n+1)
        setup = 6*a*a+7*a+(n+1)*(field+a+1)+1
        insert = a+2*a*w+a*(2*a+1)+3*field+3*a+1
        step = 2*(w*(2*b+1)+b)+5*w+2*a+9+insert
        assert meter.cost == (frame_fee+weight_fee+guards+links+stamp+setup
                              +k*step+2*a+3)
        stats.update(records=e+n, accepted_bits=len(src), accepted_cost=meter.cost,
                     differing_widths=b != a)
    stats.update([result if isinstance(result, str) else 'accepted'])
    stats.update(trials=1)
    return result


def bits(x, width):
    return bytes(x >> j & 1 for j in range(width))


def encode(n, limit, values, pairs):
    h, w = limit.bit_length(), n.bit_length()
    return (b''.join(bits(2*abs(x)+(x < 0), h+1) for x in values)
            + b''.join(bits(x, w)+bits(y, w) for x, y in pairs))


def exhaustive(rng, stats):
    for n, last in [(0, 3), (1, 13)]:
        for length in range(last+1):
            for x in range(1 << length):
                test(n, 3, 1, bits(x, length), stats)
    # Every two-pair tail on two vertices and every state of one weight.
    for x in range(256):
        test(2, 3, 2, bytes(30)+bits(x, 8), stats)
    for m in range(1, 17):
        h = m.bit_length()
        for x in range(1 << (h+1)):
            test(2, 3, m, bytes(9*(h+1))+bits(x, h+1)+bits(0b01100010, 8), stats)
    assert all(stats[k] for k in ('accepted', 'frame', 'weight', 'pair', 'permutation'))


def mutations(rng, stats):
    for n in (2, 3, 4, 5, 7, 8, 9):
        limit = (1 << n)+1
        values = [rng.randint(-limit, limit) for _ in range(5*n)]
        pairs = [(n, x) for x in range(n)]+[(0, 1), (1, 0), (0, 1)]
        rng.shuffle(pairs)
        src = encode(n, limit, values, pairs)
        test(n, 3, limit, src, stats)
        for which in ('packet', 'cells'):
            test(n, 3, limit, src, stats, which)
        for i in range(len(src)):
            t = bytearray(src)
            t[i] ^= 1
            test(n, 3, limit, t, stats)
        for i in range(1, 2*n.bit_length()+1):
            test(n, 3, limit, src[:-i], stats)
    assert stats['count'] and stats['short'] == 14


def signed(rng, stats):
    n, p, limit = 5, 3, 2
    raw = [[2, 3, 4, 2], [], [1, 1], [1], [1]]
    rows = [[1]*n, [-1]*n, [0, 1, -2, 1, 1], [1, 0, 0, 2, 1], [1, 1, 2, -1, 1]]
    order = [4, 1, 0, 3, 2]
    pairs = [(x, y) for x, row in enumerate(raw) for y in row]
    for i, x in enumerate(order):
        pairs.insert(2*i, (n, x))
    aux = Counter()
    for j in range(3):
        weights = rows if not j else [[rng.randint(-2, 2) for _ in range(n)] for _ in rows]
        if j == 1:
            weights = [[-x for x in rows[0]]]+rows[1:]
        src = encode(n, limit, sum(weights, []), pairs)
        graph, seq, e = test(n, p, limit, src, stats)
        assert (graph, seq, e) == (raw, order, 8)
        # Re-read the immutable sign and magnitude fields for a small pair
        # program. The order is checked separately, not used by this compiler.
        inputs = [(-1 if src[i] else 1)*(src[i+1]+2*src[i+2]) for i in range(0, 75, 3)]
        code, k, _ = compile_pairs(graph, p)
        total, grad, pins = reference(raw, weights, aux)
        packed(code, k, inputs, total, grad, pins, n, p, rng, aux)
        stats.update(instructions=len(code), pins=len(pins), derivatives=len(grad))
        stats['total'+str(j)] = total
    assert [stats['total'+str(i)] for i in range(3)] == [-4, 4, 0]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for case in (exhaustive, mutations, signed):
        counts = Counter()
        case(Random(182559), counts)
        print(case.__name__, *(f'{k}={counts[k]}' for k in sorted(counts)), flush=True)
