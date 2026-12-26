"""Finite checks for the reverse CRT controller. Run with python3 -B.

Compare a read-only prime tape with an overlay whose two growing CRT
fields overwrite each spent prime. Both thread a one-word workspace.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import permutations
from math import prod

from check_archive import bank, c
from check_direct import adc


def digit(b, k, radius, m, x, q, y):
    """Reduce three wide operands and take the reciprocal by powering."""
    limit = 1 << (b+1)

    def plus(u, v):
        assert 0 <= u < q and 0 <= v < q
        s = adc(b+1, u, v)
        t = adc(b+1, s, limit-q)
        return s if t < limit else t & (limit-1)

    def times(u, width, v):
        assert 0 <= v < 1 << width
        z = 0
        for i in reversed(range(width)):
            z = plus(plus(z, z), u if v >> i & 1 else 0)
        return z

    a, r, z = (times(1, k, v) for v in (radius, m, x))
    d = plus(plus(y, a), times(z, b, q-1))
    inv = 1
    for i in reversed(range(b)):
        inv = times(times(inv, b, inv), b, r if (q-2) >> i & 1 else 1)
    assert r*inv % q == 1
    return times(d, b, inv)


def wide(k, x, width, y):
    assert 0 <= y < 1 << width
    z = 0
    for i in reversed(range(width)):
        z = adc(k, adc(k, z, z), x if y >> i & 1 else 0)
        assert z < 1 << k
    return z


def retreat(L, pos):
    carry, i = divmod(adc(L, pos, (1 << L)-1), 1 << L)
    return i if carry else None


def finish(k, radius, x):
    return adc(k, x, (1 << k)-1-radius, 1) - (1 << k)


def update(b, k, radius, m, x, q, value):
    d = digit(b, k, radius, m, x, q, value)
    assert 0 <= d < q
    y = adc(k, x, wide(k, m, b, d))
    return wide(k, m, b+1, q), y


@dataclass(frozen=True)
class Controller:
    tape: int
    L: int
    b: int
    k: int
    radius: int

    def encode(self, pos, m, x):
        assert 0 <= pos < 1 << self.L and 0 <= x < m < 1 << self.k
        mask = (1 << self.k)-1
        return (pos << (2*self.k)) | ((m & mask) << self.k) | (x & mask)

    def decode(self, state):
        assert 0 <= state < 1 << (self.L+2*self.k)
        upper, x = divmod(state, 1 << self.k)
        pos, m = divmod(upper, 1 << self.k)
        return pos, m, x

    def tick(self, live, read):
        state, work = live
        pos, m, x = self.decode(state)
        i = retreat(self.L, pos)
        if i is None:
            return None
        q = (self.tape >> ((self.b+1)*i)) & ((1 << (self.b+1))-1)
        assert 2 <= q <= 1 << self.b
        value, work = read(q, work)
        return self.encode(i, *update(self.b, self.k, self.radius, m, x, q, value)), work

    def result(self, live):
        pos, _, x = self.decode(live[0])
        assert pos == 0
        return finish(self.k, self.radius, x)


@dataclass(frozen=True)
class Overlay:
    L: int
    b: int
    k: int
    radius: int

    def encode(self, pos, stack, m, x):
        d = self.k-self.b*pos
        assert 0 <= pos < 1 << self.L and d >= 1
        assert 0 <= stack < 1 << (2*self.b*pos) and 0 <= x < m < 1 << d
        payload = (stack << (2*d)) | (m << d) | x
        assert payload < 1 << (2*self.k)
        return payload

    def write(self, qs, work):
        stack = pos = transferred = 0
        for q in qs:
            assert 2 <= q <= 1 << self.b
            transferred += 2*self.b*pos
            stack = (stack << (2*self.b)) | q
            pos = adc(self.L, pos, 1)
            transferred += 2*self.b*pos
            assert pos < 1 << self.L and self.b*pos < self.k
            assert stack < 1 << (2*self.b*pos)
        transferred += 2*self.b*pos + 2*self.k
        return (pos, self.encode(pos, stack, 1, 0), work), transferred

    def decode(self, pos, payload):
        d = self.k-self.b*pos
        assert 0 <= pos < 1 << self.L and d >= 1 and 0 <= payload < 1 << (2*self.k)
        upper, x = divmod(payload, 1 << d)
        stack, m = divmod(upper, 1 << d)
        assert x < m
        return stack, m, x

    def tick(self, live, read):
        pos, payload, work = live
        i = retreat(self.L, pos)
        if i is None:
            return None
        # Read the low block only. The surviving primes are outside it.
        boundary = 2*(self.k-self.b*i)
        mask = (1 << boundary)-1
        q, m, x = self.decode(pos, payload & mask)
        assert 2 <= q <= 1 << self.b
        value, work = read(q, work)
        m, x = update(self.b, self.k, self.radius, m, x, q, value)
        new = (payload & ~mask) | self.encode(i, 0, m, x)
        assert (payload ^ new) >> boundary == 0
        return i, new, work


def check_overlay(qs, machine, cuts, target, read, reads, stats):
    """Restart with just the cursor, payload and workspace at every cut."""
    L, b, k = machine.L, machine.b, machine.k
    overlay = Overlay(L, b, k, machine.radius)
    live, transferred = overlay.write(qs, 1)
    saved = []
    reads.clear()
    for state, work in cuts:
        i, m, x = machine.decode(state)
        assert live[0] == i and live[2] == work
        stack = sum(q << (2*b*j) for j, q in enumerate(reversed(qs[:i])))
        assert overlay.decode(i, live[1]) == (stack, m, x)
        saved.append(live)
        live = overlay.tick(live, read)
        transferred += 4*(k-b*(i-1)) if i else k
    assert live is None and reads == list(reversed(qs))
    for j, start in enumerate(saved):
        reads.clear()
        live = start
        for expected in saved[j+1:]:
            live = overlay.tick(live, read)
            assert live == expected
        assert live[0] == 0 and overlay.tick(live, read) is None
        assert finish(k, overlay.radius, live[1] % (1 << k)) == target
        assert reads == list(reversed(qs[:start[0]]))
        stats.update(overlay_restarts=1, overlay_replay_advances=len(reads))
    t = len(qs)
    assert transferred == t*(4*k+4*b)+3*k
    stats.update(overlay_advances=t, overlay_bits=2*k+L, saved_bits=t*(b+1),
                 payload_traffic=transferred, padded=k > b*t+1, one_bit=b == 1 and t > 0)


def check_run(qs, b, k, radius, target, residues, stats, *, replay=False):
    """Compare every cut to exact division, independently of mixed radix."""
    t = len(qs)
    assert abs(target) <= radius and 2*radius < prod(qs) and b*t+1 <= k
    tape = sum(q << ((b+1)*i) for i, q in enumerate(qs))
    machine = Controller(tape, c(t+1), b, k, radius)
    reads = []
    transfer = b+1+machine.L+1
    paid = t*((b+1)+transfer+machine.L+1)+1
    total = t*(3*b+4*machine.L+7)+machine.L+2

    def read(q, work):
        # The affine updates need not commute. Inspect their order at every cut.
        reads.append(q)
        assert residues[q] == target % q
        return residues[q], (257*work+q) % 65536

    live = machine.encode(t, 1, 0), 1
    cuts = []
    for i in reversed(range(t+1)):
        remaining = i*(transfer+machine.L+1)+machine.L+1
        assert paid+remaining == total
        m = prod(qs[i:])
        assert m < 1 << (b*(t-i)+1)
        assert machine.decode(live[0]) == (i, m, (target+radius) % m)
        assert live[1] == (257**(t-i)+sum(q*257**j for j, q in enumerate(qs[i:]))) % 65536
        cuts.append(live)
        nxt = machine.tick(live, read)
        paid += machine.L+1
        assert len(reads) == t-i+(i > 0)
        if i == 0:
            assert nxt is None and machine.result(live) == target
        else:
            assert nxt is not None
            paid += transfer
            live = nxt
    assert reads == list(reversed(qs)) and paid == total
    stats.update(runs=1, negative=target < 0, zero=target == 0, positive=target > 0,
                 endpoints=abs(target) == radius, empty=not qs, advances=t, cuts=t+1, fee=paid)
    check_overlay(qs, machine, cuts, target, read, reads, stats)
    assert stats['overlay_restarts'] == stats['cuts']
    assert stats['overlay_advances'] == stats['advances']
    if replay:
        for j, saved in enumerate(cuts):
            reads.clear()
            for expected in cuts[j+1:]:
                saved = machine.tick(saved, read)
                assert saved == expected
            assert machine.tick(saved, read) is None
            assert machine.result(saved) == target
            assert reads == list(reversed(qs[:t-j]))
            stats.update(restarts=1, replay_advances=len(reads))


def main():
    stats = Counter()
    for L in range(9):
        for i in range(1 << L):
            assert retreat(L, i) == (i-1 if i else None)
            stats.update(cursor_tests=1)
    for k in range(1, 9):
        hi = (1 << k)-1
        assert wide(k, hi, 1, 1) == wide(k, 1, k, hi) == hi
        for radius in range(1 << k):
            for x in (0, radius, hi):
                assert finish(k, radius, x) == x-radius
                stats.update(finish_tests=1)
    for t in (0, 1, 2, 3, 4, 7, 8, 9):
        tables = permutations((2, 3, 5), t) if t <= 3 else [bank(1)[:t]]
        for qs in tables:
            assert len(qs) == t
            b = c(max(qs, default=1))
            radius = (prod(qs)-1)//2
            targets = range(-radius, radius+1) if t <= 3 else (-radius, -1, 0, 1, radius)
            for z in targets:
                check_run(qs, b, b*t+1, radius, z, {q: z % q for q in qs}, stats, replay=True)
    assert stats['restarts'] == stats['cuts']
    assert stats['replay_advances'] == stats['overlay_replay_advances']
    assert stats['one_bit'] and stats['empty']
    print('packed controller', stats)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
