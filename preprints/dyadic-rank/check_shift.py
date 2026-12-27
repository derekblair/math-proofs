"""Fixed shift wiring, dirty starts and the two phases of prime delivery.

Run with python3 -B. The signed callers in check_controller and check_inverse
supply the independent array cuts and the common CRT arithmetic.
"""
from collections import Counter
from itertools import product

from check_direct import adc


def wired(width, b, rev, u, cell):
    """Distribute the direction bit and select the source at each output."""
    out = 0
    for j in range(width):
        left = (cell >> j) if j < b else (u >> (j-b))
        right = u >> (j+b)
        out |= ((right if rev else left) & 1) << j
    return out


def transport(b, k, t):
    return t*(14*b*t + 4*k + 4*b + 6) + 3*k + 5*b + 6


class ShiftBank:
    """A phase bit and a bank of b*t bits. The counters are observers."""
    def __init__(self, b, width, u, rev=False):
        assert 0 <= u < 1 << width
        self.b, self.width, self.u, self.rev = b, width, u, rev
        self.mask = (1 << b)-1
        self.bill = Counter()

    def shift(self, cell):
        assert 0 <= cell <= self.mask
        self.u = wired(self.width, self.b, self.rev, self.u, cell)
        self.bill.update(bank=2*self.width, selectors=self.width,
                         copies=4*self.width)

    def load(self, qs, k):
        self.rev = False
        self.bill.update(phase=1)
        for q in qs:
            assert 2 <= q <= 1 << self.b
            carry, low = divmod(adc(self.b+1, q, (2 << self.b)-2, 1), 2 << self.b)
            assert carry == 1 and low == q-1 and 0 < low <= self.mask
            self.bill.update(phase=1, tests=1, delivery=self.b+1, columns=self.b+1)
            self.shift(low)
        self.rev = True
        self.bill.update(phase=2, tests=1, registers=2*k)

    def take(self, k):
        assert self.rev
        low = self.u & self.mask
        self.bill.update(phase=1, tests=1, columns=self.b)
        if adc(self.b, low, self.mask) < 1 << self.b:
            assert self.u == 0
            self.bill.update(bank=self.b, copies=3*self.b, registers=k)
            return None
        q = adc(self.b, low, 0, 1)
        self.bill.update(columns=self.b, registers=4*k)
        old = self.u
        self.shift(0)
        assert self.u < old and 2 <= q <= 1 << self.b
        return q


def check_restarts(qs, machine, cuts, target, read, reads, stats, update, finish):
    b, k, t = machine.b, machine.k, len(qs)
    width = b*t
    bank = ShiftBank(b, width, (1 << width)-1)
    bank.load(qs, k)
    saved = []
    reads.clear()
    m, x, w = 1, 0, 1
    for state, work in cuts:
        i, modulus, value = machine.decode(state)
        assert (m, x, w) == (modulus, value, work)
        assert bank.u == sum((q-1) << (b*j) for j, q in enumerate(reversed(qs[:i])))
        saved.append((bank.u, m, x, w))
        q = bank.take(k)
        if i:
            assert q == qs[i-1]
            y, w = read(q, w)
            m, x = update(b, k, machine.radius, m, x, q, y)
        else:
            assert q is None
    assert reads == list(reversed(qs)) and finish(k, machine.radius, x) == target
    assert bank.bill == Counter(phase=2*t+4, tests=2*t+2, delivery=t*(b+1),
                                columns=t*(3*b+1)+b, bank=4*width*t+b,
                                registers=4*k*t+3*k, selectors=2*width*t,
                                copies=8*width*t+3*b)
    units = sum(bank.bill.values())
    assert units == transport(b, k, t)
    assert width+2*k+1 <= 3*k
    stats.update(shift_bits=width+2*k+1, shift_units=units,
                 shift_copies=bank.bill['copies'], shift_muxes=bank.bill['selectors'])
    for j, (old, m, x, w) in enumerate(saved):
        reads.clear()
        resumed = ShiftBank(b, width, old, rev=True)
        for expected in saved[j+1:]:
            q = resumed.take(k)
            y, w = read(q, w)
            m, x = update(b, k, machine.radius, m, x, q, y)
            assert (resumed.u, m, x, w) == expected
        assert resumed.take(k) is None
        assert finish(k, machine.radius, x) == target
        i = t-j
        assert reads == list(reversed(qs[:i]))
        assert sum(resumed.bill.values()) == i*(7*width+4*k+2*b+2)+k+5*b+2
        stats.update(shift_restarts=1, shift_replay_advances=i)


def main():
    stats = Counter()
    for b in range(5):
        for width in range(10):
            mask = (1 << width)-1
            for u, d in product(range(1 << width), range(1 << b)):
                assert wired(width, b, False, u, d) == ((u << b) | d) & mask
                assert wired(width, b, True, u, d) == u >> b
                stats.update(wire_pairs=1)
        primes = [q for q in (2, 3, 5, 7, 11, 13) if q <= 1 << b]
        for t in range(4):
            width, k = b*t, b*t+1
            if width > 9:
                continue
            for qs in product(primes, repeat=t):
                for old in range(1 << width):
                    bank = ShiftBank(b, width, old)
                    bank.load(qs, k)
                    assert bank.u == sum((q-1) << (b*j) for j, q in enumerate(reversed(qs)))
                    assert [bank.take(k) for _ in qs] == list(reversed(qs))
                    assert bank.take(k) is None
                    assert sum(bank.bill.values()) == transport(b, k, t)
                    stats.update(dirty_starts=1, top_carries=sum(q == 1 << b for q in qs))
    assert stats['top_carries']
    print('fixed shift', stats)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
