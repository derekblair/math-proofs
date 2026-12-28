"""Bounded one-head tape checks. Count symbol tests, writes, moves and guard columns."""
from collections import Counter, deque
from itertools import product

from check_flat import need, reserve
from check_inplace import InPlace, span
from check_pages import width
from check_relocate import check_page
from check_slab import bits
from check_supply import pack_graph


class Tape:
    """The two ends at the head are the only accessible cells. Empty means blank."""
    def __init__(self, initial=()):
        self.left, self.right = [], deque(initial)
        self.work = self.growth = self.reads = self.writes = 0

    def home(self):
        while self.left:
            self.right.appendleft(self.left.pop())
            self.work += 1

    def access(self, i, write=None):
        assert not self.left and i >= 0
        length, before = len(self.right), self.work
        while True:
            self.work += 1
            if not self.right or len(self.left) == i:
                break
            self.left.append(self.right.popleft())
            self.work += 1
        value = self.right[0] if self.right else 0
        if write is None:
            self.reads += 1
        else:
            self.writes += 1
            if self.right:
                self.right[0] = write
                self.work += 1
        self.home()
        assert self.work-before == 3*min(i, length)+1+(write is not None and i < length)
        return value

    def grow(self, z):
        assert not self.left
        length, before = len(self.right), self.work
        for _ in range(z):
            self.work += 1
            if not self.right:
                self.right.append(0)
                self.work += 1
            self.left.append(self.right.popleft())
            self.work += 1
        self.home()
        cost = self.work-before
        assert cost == 3*z+max(0, z-length) <= 4*z
        self.growth += cost

    def load(self, start, w):
        return sum(self.access(start+j) << j for j in range(w))

    def store(self, start, w, value):
        assert 0 <= value < 1 << w
        for j in range(w):
            self.access(start+j, (value >> j) & 1)


def primitives():
    """Include oversized indices and scans shorter than the written prefix."""
    stats = Counter()
    for n in range(7):
        for data in product((0, 1), repeat=n):
            for i in (*range(9), 2**64+1):
                tape = Tape(data)
                assert tape.access(i) == (data[i] if i < n else 0)
                assert tuple(tape.right) == data
                for bit in (0, 1):
                    tape.access(i, bit)
                    want = data[:i]+(bit,)+data[i+1:] if i < n else data
                    assert tuple(tape.right) == want and not tape.left
                stats.update(reads=1, writes=2, misses=3*(i >= n))
            for z in range(9):
                tape = Tape(data)
                tape.grow(z)
                assert tuple(tape.right) == data+(0,)*max(0, z-n) and not tape.left
                stats['scans'] += 1
    return stats


class Spool:
    """Run the two surveys, overlapping moves and edits using tape operations."""
    def __init__(self, port=None, *, capacity=None):
        self.tape = Tape()
        self.port, self.columns = port, 0
        self.bias = 0
        if capacity is not None:
            assert port is not None and 0 <= capacity < 1 << port
            self.bias = (1 << port)-1-capacity
        self.m = self.c = self.d = self.base = 0

    def length(self, i):
        return self.tape.load(i*self.d, self.d)

    def survey(self):
        gap = next((i for i in range(self.m) if not self.length(i)), self.m)
        return gap, sum(self.length(i) for i in range(self.m))

    def start(self, i):
        return self.base+sum(self.length(j) for j in range(i))

    def read(self, i, w):
        if i < self.m and self.length(i) == w and w:
            return self.tape.load(self.start(i), w)
        return None

    def insert(self, w, x):
        t = self.tape
        gap, live = self.survey()
        m, c = max(self.m, gap+1), max(self.c, live+w)
        if self.port is not None:
            # The offset affects only the carry test. Tape cells still start at zero.
            end, columns = reserve(self.port, self.bias, m, c)
            self.columns += columns
            assert columns == (2*m.bit_length()+2)*self.port
            if end is None:
                return None
            assert end == self.bias+span(m, c)
        if (m, c) != (self.m, self.c):
            d = c.bit_length()
            t.grow(m*d+c)
            for j in reversed(range(live)):
                t.access(m*d+j, t.access(self.base+j))
            for j in reversed(range(m)):
                t.store(j*d, d, self.length(j) if j < self.m else 0)
            self.m, self.c, self.d, self.base = m, c, d, m*d
        i, total = self.survey()
        assert i == gap and total == live and total+w <= c
        start = self.start(i)
        for j in reversed(range(start, self.base+total)):
            t.access(j+w, t.access(j))
        t.store(start, w, x)
        t.store(i*self.d, self.d, w)
        return i

    def drop(self, i):
        if i >= self.m or not (w := self.length(i)):
            return False
        t = self.tape
        for j in range(self.start(i)+w, self.start(self.m)):
            t.access(j-w, t.access(j))
        t.store(i*self.d, self.d, 0)
        return True


def history(ops, stats):
    """Compare all cells, even stale bits, with the extending array after each edit."""
    pool, ref, live = Spool(), InPlace(bytearray(), True), {}
    t = pool.tape
    bound = 0
    for h, op in enumerate(ops, 1):
        if isinstance(op, tuple):
            w, x = op
            assert w > 0
            gap = next(i for i in range(len(live)+1) if i not in live)
            before, d = t.growth, pool.d
            assert pool.insert(w, x) == gap == ref.prepare(w) == ref.insert(w, x)
            stats['reuse'] += before == t.growth
            stats['widen'] += 0 < d < pool.d
            live[gap] = op
        else:
            hit = op in live
            assert pool.drop(op) == ref.drop(op) == hit
            live.pop(op, None)
            stats['missed_drops'] += not hit
        m, c = need(ops[:h])
        d = c.bit_length()
        f = m*d+c
        assert (pool.m, pool.c) == (m, c) == (ref.m, ref.c)
        assert not t.left and len(t.right) == ref.pushes == f
        assert (t.reads, t.writes) == (ref.reads, ref.writes)
        assert bytes(t.right) == ref.ram
        words = [live.get(i, (0, 0)) for i in range(m)]
        image = b''.join(bits(w, d) for w, _ in words)+b''.join(bits(x, w) for w, x in words)
        assert ref.ram[:len(image)] == image
        allowance = h*(4*f+3*m*d+2*c)
        bound = (3*f+2)*allowance+3*f*h+f
        assert ref.probes <= allowance and t.growth <= 3*f*h+f
        assert t.work <= (3*f+2)*ref.probes+t.growth <= bound
        stats['prefixes'] += 1
    stats.update(histories=1, probes=ref.probes, growth=t.growth, work=t.work, bound=bound)
    return pool


def finite():
    """Compare the capped tape against each successful prefix of the uncapped tape."""
    stats = Counter()
    for ops in product(((1, 1), (4, 10), (8, 233), 0, 1, 2**64), repeat=4):
        f = span(*need(ops))
        for a in range(7):
            cap = (1 << a)-1
            pool, ref = Spool(a), Spool()
            t, h = pool.tape, len(ops)
            ok = True
            for j, op in enumerate(ops, 1):
                z = span(*need(ops[:j]))
                if isinstance(op, tuple):
                    before = bytes(t.right), t.writes, t.growth, pool.m, pool.c
                    got = pool.insert(*op)
                    assert (got is None) == (z > cap)
                    if got is None:
                        assert before == (bytes(t.right), t.writes, t.growth, pool.m, pool.c)
                        ok = False
                        break
                    assert got == ref.insert(*op)
                else:
                    assert pool.drop(op) == ref.drop(op)
                assert len(t.right) == z <= cap and t.right == ref.tape.right
                assert t.work == ref.tape.work
            assert ok == (f.bit_length() <= a) and not t.left
            limit = h*(2*h.bit_length()+2)*a
            assert pool.columns <= limit
            assert t.work+pool.columns <= h*((3*cap+2)*7*cap+4*cap)+limit
            stats.update(successes=ok, refusals=not ok, columns=pool.columns)
    return stats


def signed():
    """Read and release a protected page. Check its jobs and signed pins by enumeration."""
    stats = Counter()
    for n, p, sparse in product(range(5), range(4), (False, True)):
        rows = [[j for j in reversed(range(n)) if i != j and
                 (not sparse or (2*i+j) % 3)]*2 for i in range(n)]
        w, word = width(n), pack_graph(rows, p)
        pool = history([(w, word), (3, 5), (4, 12), 1, (6, 55), 2, 2**64+1], stats)
        t = pool.tape
        before = t.work
        saved = pool.read(0, w)
        assert saved == word and pool.drop(0)
        assert t.work-before <= (3*len(t.right)+2)*2*(3*pool.base+2*pool.c)
        assert pool.read(0, w) is None and pool.read(1, 6) == 55
        check_page(n, rows, p, saved, stats)
    return stats


def main():
    print('tape primitives', dict(primitives()))
    stats = Counter()
    history([], stats)
    for ops in product(((1, 0), (1, 1), (2, 3), (5, 21), 0, 1, 4), repeat=4):
        history(ops, stats)
    for w in (7, 8, 15, 16, 31, 32):
        history([(w, (1 << w)-1), (1, 1), 0, (w-1, 0), (1, 0), 1, (w+1, 1 << w),
                 2, (2, 3), 0, 1, 2, 2**64+1, (2*w+3, 7)], stats)
    assert stats['reuse'] and stats['widen'] and stats['missed_drops']
    print('tape histories', dict(stats))
    print('capped runs', dict(finite()))
    example = Counter()
    pool = history([(2, 1), (5, 21), 0, (4, 12)], example)
    assert len(pool.tape.right) == 17 and example['probes'] == 134
    print('Section 229', dict(example))
    print('signed histories (costs before readback)', dict(signed()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
