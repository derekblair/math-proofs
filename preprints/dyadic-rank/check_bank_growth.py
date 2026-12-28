"""Model bounded capacity growth, partial wipes, planned traces and two-port moves."""
from collections import Counter
from itertools import product
from types import SimpleNamespace

from check_flat import Columns, Flat, need, replay, reserve
from check_pages import width
from check_relocate import move_gate, relocate
from check_supply import pack_graph


class View(Flat):
    """Use the parent memory's address port even when few cells exist."""
    def __init__(self, mem, k, m, c):
        self.mem, self.a, self.k, self.m, self.c = mem, mem.a, k, m, c
        self.d = c.bit_length()
        self.base = k+m*self.d
        self.end = self.base+c
        self.reads = self.writes = 0
        assert self.end <= len(mem.ram)

    @property
    def ram(self):
        return self.mem.ram


class Memory:
    def __init__(self, a):
        self.a, self.ram = a, bytearray()
        self.requests = self.copies = self.fills = self.peak = self.bill = self.high = 0

    def expand(self):
        a, n = self.a, len(self.ram)
        meter = Columns()
        cap = meter.adc(a, n, n, 1)
        assert cap == n+n+1 < 1 << a
        dst = bytearray()
        before = meter.count
        i = 0
        while meter.before(a, i, cap):
            assert i == len(dst)
            dst.append(0)
            i = meter.advance(a, i, 1)
        # Size transfer, cursor initialization, tests, branches, increments and writes.
        fill = 2*a+1 + a + meter.count-before + cap+1 + cap*(a+2)
        assert fill == cap*(3*a+3)+4*a+2
        self.fills += cap
        self.peak = max(self.peak, n+cap)
        self.requests += 1
        before, i = meter.count, n
        while True:
            z = meter.adc(a, i, (1 << a)-1)
            if z < 1 << a:
                break
            i = z % (1 << a)
            dst[i] = self.ram[i]
            self.copies += 1
        assert i == 0 and dst == self.ram+bytes(cap-n)
        # Successful capacity test, doubling, request, retirement and copy loop.
        self.bill += a+1 + a+2 + fill + meter.count-before + n+1 + 2*n*(a+2)
        self.ram = dst

    def lease(self, k, m, c, stats):
        old, a, j, prior = bytes(self.ram), self.a, self.requests, self.bill
        z = k+m*c.bit_length()+c
        end, columns = reserve(a, k, m, c)
        assert columns == (2*m.bit_length()+2)*a
        if z >= 1 << a:
            assert end is None and self.ram == old and self.bill == prior
            stats['overflow'] += 1
            return None
        assert end == z
        meter = Columns()
        while meter.before(a, len(self.ram), end):
            assert self.requests < a
            self.expand()
        assert meter.count == (self.requests-j+1)*a
        self.high = max(self.high, z)
        cap, r = len(self.ram), self.requests
        assert r == self.high.bit_length() and cap == (1 << r)-1
        assert self.high <= cap <= 2*self.high
        assert self.copies+r == cap and self.fills+r == 2*cap
        assert self.peak == cap+cap//2 <= 3*self.high
        assert self.bill+2*r == (9*a+11)*cap+a*r
        assert prior <= self.bill <= (20*a+22)*self.high
        assert self.bill-prior+2*(r-j) == (9*a+11)*(cap-len(old))+a*(r-j)
        dirty = max(0, min(len(old), z)-k)
        view, wipe = View(self, k, m, c), Columns()
        assert view.clear(k, dirty, wipe) == k+dirty
        assert wipe.count == a*dirty and view.probes == dirty
        reference = bytearray(old+bytes(cap-len(old)))
        reference[k:z] = bytes(z-k)
        assert self.ram == reference
        stats.update(leases=1, expansions=r-j, reused=r == j, wiped=dirty,
                     partial=0 < dirty < z-k)
        return view


def growth():
    stats = Counter()
    for a in range(8):
        # Every reachable capacity and every target end, with nonzero stale slack.
        for j, z in product(range(a+1), range((1 << a)+2)):
            for k in sorted({0, z//2, z}):
                mem = Memory(a)
                assert mem.lease(0, 0, (1 << j)-1, stats) is not None
                mem.ram[:] = bytes([1])*len(mem.ram)
                pool = mem.lease(k, 0, z-k, stats)
                assert (pool is None) == (z >= 1 << a)
                stats['transitions'] += 1
    for a, m, c in product(range(4, 8), range(5), range(18)):
        mem = Memory(a)
        bottom = mem.lease(2, 2, 4, stats)
        assert bottom.insert(3, 5) == 0
        for _ in range(2):
            saved = bytes(mem.ram[:bottom.end])
            upper = mem.lease(bottom.end, m, c, stats)
            if upper is not None:
                if m and c:
                    assert upper.insert(c, (1 << c)-1) == 0
                    assert not upper.release(upper.end)[0] and upper.drop(0)
                assert upper.release(upper.end)[:2] == (True, bottom.end)
                stats['returns'] += 1
            assert bottom.read(0, 3) == 5 and mem.ram[:bottom.end] == saved
    return stats


def layout(ops):
    """Include the candidate handle of a refused zero-width request."""
    live = {}
    m = c = 0
    for op in ops:
        if isinstance(op, tuple):
            w, _ = op
            gap = next(i for i in range(len(live)+1) if i not in live)
            m, c = max(m, gap+1), max(c, sum(live.values())+w)
            if w:
                live[gap] = w
        else:
            live.pop(op, None)
    assert need(ops) == (None if (0, 0) in ops else (m, c))
    return m, c


def planned():
    stats = Counter()
    for ops in product(((0, 0), (1, 0), (2, 3), (5, 21), 0, 1, 4), repeat=4):
        m, c = layout(ops)
        for k in (0, 3):
            z = k+m*c.bit_length()+c
            a = z.bit_length()
            if a:
                assert Memory(a-1).lease(k, m, c, stats) is None
            mem = Memory(a)
            pool = mem.lease(k, m, c, stats)
            assert not pool.probes
            assert replay(pool, ops, stats) == ((0, 0) not in ops)
            stats['planned'] += 1
    return stats


def calls():
    stats = Counter()
    for n, p, sparse in product(range(7), range(5), (False, True)):
        graph = [[j for j in range(n) if j != i and (not sparse or (i+j) % 3)]*2
                 for i in range(n)]
        w, word = width(n), pack_graph(graph, p)
        m, c, s, d = 3, w+7, 5, 2*w+13
        y, v = m*c.bit_length()+c, s*d.bit_length()+d
        a, b = y.bit_length()+1, v.bit_length()+3
        left = Memory(a)
        src = left.lease(0, m, c, stats)
        assert src.gate(w)[0] == 0 and src.insert(w, word) == 0
        assert src.insert(3, 5) == 1 and src.insert(4, 9) == 2
        assert src.insert(1, 1) is None and src.drop(1)
        assert src.probes <= 6*(3*m*src.d+2*c)
        old = bytes(src.ram)
        for new_width in (v.bit_length()-1, b):
            right = Memory(new_width)
            before = src.probes
            assert move_gate(src, SimpleNamespace(m=s, c=d))[0]
            dst = right.lease(0, s, d, stats)
            if new_width < b:
                assert dst is None and not right.ram and src.ram == old
                continue
            relocate(src, dst)
            assert src.probes-before+dst.probes == m*(src.d+dst.d)+2*(w+4) <= 2*y+v
            assert len(left.ram)+right.peak <= 2*y+3*v and src.ram == old
            count = dst.probes
            assert dst.read(0, w) == word and dst.drop(0)
            assert dst.probes-count <= 2*(3*s*dst.d+2*d)
            assert dst.read(2, 4) == 9 and dst.read(0, w) is None
            stats['calls'] += 1
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('growth', dict(growth()))
    print('histories', dict(planned()))
    print('switches', dict(calls()))
