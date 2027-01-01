"""Run with python3 -B. Supply tensor mixture words from packed digits.

No normalized coefficient arrays, power tables or formula trees in the
grid producer. Count ripple-adder columns for coefficient preparation and
the fixed ROM bits read, separately from the existing wiring charge.
The reference builds trees, uses a modular inverse and receives the
unpacked tables. The outer compiler and final tape use host storage.
"""
from collections import Counter
from pathlib import Path
import re
from unittest.mock import patch

import check_cut_bank_moment as moment
from check_bias_readback import adc
from check_cut_bank_grid import collect, mixture, padding, scalar
from check_cut_bank_layers import ADD, COPY, END, MUL, UP
from check_cut_build import Tape
from check_cut_layers import count, levels
from check_tiled import coefficients


WIDTH, BIAS = (3, 2, 5), (2, 1, 8)


def packed():
    path = Path(__file__).resolve().parents[2] / 'lean/MathProofs/DyadicRank/Rank48.lean'
    words = re.findall(r'0x[0-9a-fA-F]+', path.read_text())
    data = bytearray()
    for word, width in zip(words[:3], WIDTH, strict=True):
        data.extend(int(word, 16).to_bytes(96*width, 'little'))
    assert len(data) == 960
    return bytes(data)


ROM = packed()


def normalize(side, raw, q, b):
    """Five or fewer iterations of Bits.times, followed by zero or four shifts."""
    w = b+1
    assert 2 < q <= 1 << b and q & 1 and 0 <= raw < 1 << WIDTH[side]
    z = raw-BIAS[side]
    unit, acc, cells = (q-1 if z < 0 else 1), 0, 0
    for i in reversed(range(WIDTH[side])):
        for y in (acc, unit if abs(z) >> i & 1 else 0):
            total, a = adc(w, acc, y)
            sub, c = adc(w, total, (1 << w)-q)
            acc = sub & ((1 << w)-1) if sub >> w else total
            cells += a+c
            assert 0 <= acc < q
    if side == 2:
        for _ in range(4):
            twice, a = adc(w, acc, q if acc & 1 else 0)
            assert not twice & 1 and twice < 2*q
            acc = twice >> 1
            cells += a
    assert cells == (12, 8, 24)[side]*w
    return acc, cells


class Words:
    """Decode even fields crossing byte boundaries. Output requests are transposed."""
    def __init__(self, post, q, b, stats):
        self.post, self.q, self.b, self.stats = post, q, b, stats

    def __getitem__(self, i):
        if self.post:
            col, branch = divmod(i, 48)
            side = 2
        else:
            side, j = divmod(i, 48*16)
            branch, col = divmod(j, 16)
            assert side < 2
        assert 0 <= branch < 48 and 0 <= col < 16
        pos = (0, 2304, 3840)[side]+(branch*16+col)*WIDTH[side]
        raw = 0
        for j in range(WIDTH[side]):
            a, k = divmod(pos+j, 8)
            raw |= ((ROM[a] >> k) & 1) << j
        word, cost = normalize(side, raw, self.q, self.b)
        self.stats['columns'] += cost
        self.stats['rom_bits'] += WIDTH[side]
        self.stats[('left', 'right', 'post')[side]] += 1
        return word


def streams(d, z, e, b, q, stats):
    """All shapes and streams, with no gate-count or coefficient inputs."""
    m = levels(d)
    n, h, v = 4**m, count(z, d), count(e, d)
    batch = h*v
    rows = 2*batch*n*n
    yield rows, padding(d, z, e, v, n, rows)
    for _ in range(m):
        rows = 96*batch*(n//4)**2
        yield rows, mixture(Words(False, q, b, stats), b, batch, n, rows, True)
        batch *= 48
        n //= 4
    yield batch, scalar(batch)
    for _ in range(m):
        batch //= 48
        n *= 4
        rows = batch*n*n
        yield rows, mixture(Words(True, q, b, stats), b, batch, n, rows, False)
    yield d*e, collect(d, e, h, v, n)


class PackedFlow(moment.Flow):
    """Only non-grid stages use the original formula suppliers."""
    def __init__(self, size, q, b, tensor, stats, cost, result):
        Tape.__init__(self)
        self.q, self.b, self.stats, self.ends = q, b, stats, []
        self.s, self.k, self.next = size, cost, 1
        self.w, self.result, self.fee = (cost+1).bit_length(), result, 0
        self.meter = Counter()

    def grid(self, ports, d, z, e):
        base = ports[0].base if ports else self.next
        slots = len(ports)
        assert slots == z*(d+e)
        assert all(a == moment.Port(base, slots, i) for i, a in enumerate(ports))
        w, mask = self.w, (1 << self.w)-1
        for rows, events in streams(d, z, e, self.b, self.q, self.meter):
            start = cur = self.next
            assert start == 1+len(self.ops)
            tags = moves = copies = gates = 0
            before = self.meter['columns']
            for tag, key in events:
                tags += 1
                if tag == END:
                    assert next(events, None) is None
                    break
                if tag == UP:
                    cur, _ = adc(w, cur, 0, 1)
                    moves += 1
                elif tag in (ADD, MUL):
                    assert cur > start
                    prev, _ = adc(w, cur, mask)
                    self.put(1 if tag == ADD else 2, self.s+(prev & mask), self.s+cur)
                    cur = prev & mask
                    gates += 1
                    moves += 1
                elif tag == COPY:
                    assert 0 <= key < slots
                    src, _ = adc(w, base, key)
                    assert base <= src < start
                    self.put(0, self.s+cur, 1)
                    self.put(2, self.s+cur, self.s+src)
                    gates += 2
                    copies += 1
                else:
                    assert tag in (1, 2)
                    self.put(0, self.s+cur, tag-1)
                    gates += 1
                assert start <= cur <= self.k+1
            else:
                raise AssertionError('missing stop')
            base, slots = start, rows
            assert cur == base+rows and rows <= gates and tags <= 2*gates+1
            assert self.meter['columns']-before <= 6*gates
            self.next, _ = adc(w, start, gates)
            assert self.next == 1+len(self.ops) <= self.k+1
            self.ends.append(len(self.ops))
            fee = 3*tags+moves*w+copies*(w+1)+w
            assert fee <= (gates+1)*(2*w+7)
            self.fee += fee
            self.result.update(tags=tags, moves=moves, copies=copies, stages=1, empty=not rows)
            self.meter.update(grid_gates=gates, grid_tags=tags, grid_tables=1)
        assert slots == d*e
        self.result.update(grids=1, rank48=d > 1, empty_batches=not z)
        return [moment.Port(base, slots, i) for i in range(slots)]


def words():
    tables = coefficients()
    stats = Counter()
    for q in [*range(3, 128, 2), 257, 65537, 2**31-1, 2**61-1]:
        for b in (q.bit_length(), q.bit_length()+3):
            for side, width in enumerate(WIDTH):
                scale = pow(16, -1, q) if side == 2 else 1
                for raw in range(1 << width):
                    word, cells = normalize(side, raw, q, b)
                    assert word == (raw-BIAS[side])*scale % q
                    stats.update(raw=1, raw_columns=cells)
    for q in (3, 5, 7, 17, 31, 127, 257, 65537, 2**31-1, 2**61-1):
        for b in (q.bit_length(), q.bit_length()+1):
            for side, matrix in enumerate(tables):
                reader = Words(side == 2, q, b, stats)
                scale = pow(16, -1, q) if side == 2 else 1
                for i, entry in enumerate(x for row in matrix for x in row):
                    assert reader[i+(768 if side == 1 else 0)] == entry*scale % q
    report('words', stats)


def report(name, stats):
    print(name, ' '.join(f'{k}={stats[k]}' for k in sorted(stats)), flush=True)


def check(name, test):
    stats = Counter()

    def build(*args):
        live = PackedFlow(*args)
        meters.append(live.meter)
        return live

    meters = []
    with patch.object(moment, 'Flow', build):
        test()
    for meter in meters:
        assert meter['columns'] <= 6*meter['grid_gates']
        stats.update(meter)
    assert stats['left'] == stats['right'] == stats['post'] > 0
    report(name, stats)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    words()
    check('field_supply', moment.check)
    check('signed_supply', moment.signed)
