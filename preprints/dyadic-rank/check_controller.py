"""Finite checks for the reverse CRT controller. Run with python3 -B.

Compare a read-only prime tape with two overlays and a fixed shift
register. All thread a one-word workspace.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import permutations
from math import prod

from check_archive import bank, c
from check_direct import adc
from check_shift import check_restarts


def field_words(b, q):
    """Modular addition and double-and-add multiplication on ripple words."""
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

    return plus, times


def digit(b, k, radius, m, x, q, y):
    """Reduce three wide operands and take the reciprocal by powering."""
    plus, times = field_words(b, q)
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


class RoutedOverlay:
    """State is (field width, payload, workspace). Counters observe the schedule."""

    def __init__(self, b, k, radius):
        self.b, self.k, self.radius = b, k, radius
        self.a, self.n = c(k+1), 2*k
        self.muxes = self.columns = self.traffic = 0
        self.flips = self.tests = self.delivered = 0

    def add(self, width, x, y, carry=0):
        self.columns += width
        return adc(width, x, y, carry)

    def shift(self, d, y, *, left):
        assert 0 <= d < 1 << self.a and 0 <= y < 1 << self.n
        mask = (1 << self.n)-1
        for j in range(self.a):
            stride = 1 << j
            other = y << stride if left else y >> stride
            select = mask if d & stride else 0
            assert not select or other <= mask
            y = (y & (mask ^ select)) | (other & select)
            self.muxes += self.n
        return y

    def split(self, d, y):
        high = self.shift(d, y, left=False)
        aligned = self.shift(d, high, left=True)
        self.flips += self.n
        carry, low = divmod(self.add(self.n, y, (1 << self.n)-1-aligned, 1), 1 << self.n)
        assert carry == 1
        return low, high

    def join(self, d, low, high):
        assert 0 <= low < 1 << d
        y = self.add(self.n, low, self.shift(d, high, left=True))
        assert y < 1 << self.n
        return y

    def write(self, qs, work):
        d, stack = self.k, 0
        for q in qs:
            self.tests += 1
            self.delivered += self.b+1
            assert 2 <= q <= 1 << self.b
            carry, d = divmod(self.add(self.a, d, (1 << self.a)-1-self.b, 1), 1 << self.a)
            assert carry == 1 and d > 0
            stack = (stack << (2*self.b)) | q
            self.traffic += 2*self.n
        self.tests += 1
        self.traffic += 2*self.n
        return d, self.join(d, 0, self.join(d, 1, stack)), work

    def tick(self, live, read):
        d, payload, work = live
        self.tests += 1
        if self.add(self.a, d, (1 << self.a)-1-self.k, 1) >= 1 << self.a:
            assert d == self.k
            self.traffic += self.k
            return None
        nxt = self.add(self.a, d, self.b)
        assert d < nxt <= self.k
        x, upper = self.split(d, payload)
        m, stack = self.split(d, upper)
        stack, q = divmod(stack, 1 << (2*self.b))
        assert 2 <= q <= 1 << self.b
        value, work = read(q, work)
        m, x = update(self.b, self.k, self.radius, m, x, q, value)
        self.traffic += 2*self.n
        return nxt, self.join(nxt, x, self.join(nxt, m, stack)), work


def check_routed(qs, overlay, saved, target, read, reads, stats):
    """Match every bit of the earlier overlay, replacing its cursor by a width."""
    b, k, radius = overlay.b, overlay.k, overlay.radius
    route = RoutedOverlay(b, k, radius)
    a, n, t = route.a, route.n, len(qs)
    assert a+n <= 3*k
    reads.clear()
    live = route.write(qs, 1)
    cuts = []
    for i, payload, work in saved:
        assert live == (k-b*i, payload, work)
        cuts.append(live)
        live = route.tick(live, read)
    assert live is None and reads == list(reversed(qs))
    assert route.muxes == n*a*(6*t+2)
    assert route.columns == n*(4*t+2)+a*(3*t+1)
    assert route.traffic == n*(4*t+2)+k
    assert (route.flips, route.tests, route.delivered) == (2*n*t, 2*t+2, t*(b+1))
    units = route.muxes+route.columns+route.traffic+route.flips+route.tests+route.delivered
    assert units == t*(12*k*a+20*k+3*a+b+3)+4*k*a+9*k+a+2
    stats.update(routed_bits=n+a, routed_muxes=route.muxes, routed_columns=route.columns,
                 routed_traffic=route.traffic, routed_flips=route.flips, routed_tests=route.tests,
                 delivered=route.delivered, routed_units=units)
    for j, live in enumerate(cuts):
        reads.clear()
        resumed = RoutedOverlay(b, k, radius)
        for expected in cuts[j+1:]:
            live = resumed.tick(live, read)
            assert live == expected
        assert resumed.tick(live, read) is None
        assert finish(k, radius, live[1] % (1 << k)) == target
        i = t-j
        assert reads == list(reversed(qs[:i]))
        assert resumed.muxes == 6*n*a*i
        assert resumed.columns == 4*n*i+a*(2*i+1)
        assert resumed.traffic == 2*n*i+k
        assert (resumed.flips, resumed.tests, resumed.delivered) == (2*n*i, i+1, 0)
        stats.update(routed_restarts=1, routed_replay_advances=len(reads))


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
    check_routed(qs, overlay, saved, target, read, reads, stats)
    assert stats['routed_restarts'] == stats['overlay_restarts']
    assert stats['routed_replay_advances'] == stats['overlay_replay_advances']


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
    check_restarts(qs, machine, cuts, target, read, reads, stats, update, finish)
    assert stats['shift_restarts'] == stats['cuts']
    assert stats['shift_replay_advances'] == stats['overlay_replay_advances']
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
    for k in range(1, 6):
        route = RoutedOverlay(0, k, 0)
        for d in range(1 << route.a):
            for y in range(1 << route.n):
                low, high = route.split(d, y)
                assert (high, low) == divmod(y, 1 << d)
                assert route.join(d, low, high) == y
                stats.update(split_join_tests=1)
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
