"""Bounded checks for addressing a compact pool inside a single dirty bit RAM."""
from collections import Counter
from itertools import product

from check_destination import expected
from check_pages import decode, width
from check_pool import signed
from check_slab import bits
from check_supply import pack_graph


class Columns:
    def __init__(self):
        self.count = 0

    def adc(self, n, x, y, carry=0):
        assert 0 <= x < 1 << n and 0 <= y < 1 << n
        z = 0
        for j in range(n):
            carry, bit = divmod(carry + ((x >> j) & 1) + ((y >> j) & 1), 2)
            z |= bit << j
            self.count += 1
        return z + (carry << n)

    def before(self, n, x, y):
        return self.adc(n, x, (1 << n)-1-y, 1) < 1 << n

    def advance(self, n, x, step):
        z = self.adc(n, x, step)
        assert z < 1 << n
        return z


def reserve(a, k, m, c):
    """Each adder still runs on failure. An absent input supplies zero bits."""
    meter = Columns()

    def pack(x):
        return x if x < 1 << a else None

    def add(x, y):
        z = meter.adc(a, x or 0, y or 0)
        return None if x is None or y is None else pack(z)

    z = 0
    for j in reversed(range(m.bit_length())):
        z = add(add(z, z), pack(c.bit_length() if (m >> j) & 1 else 0))
    end = add(add(pack(k), z), pack(c))
    return end, meter.count


def dirty(a):
    return bytearray((i*i + i + 3) % 11 < 7 for i in range((1 << a)-1))


class Flat:
    """All counted accesses use absolute addresses in the same mutable array."""
    def __init__(self, ram, k, m, c):
        self.ram, self.k, self.m, self.c = ram, k, m, c
        self.d = c.bit_length()
        self.reads = self.writes = 0
        self.a = a = len(ram).bit_length()
        assert len(ram) == (1 << a)-1
        self.end, self.columns = reserve(a, k, m, c)
        wipe = Columns()
        if self.end is not None:
            self.base = self.clear(k, m*self.d, wipe)
            assert self.clear(self.base, c, wipe) == self.end
        self.wipe_columns = wipe.count

    @property
    def probes(self):
        return self.reads + self.writes

    def get(self, start, n):
        assert self.k <= start <= start+n <= self.end <= len(self.ram)
        self.reads += n
        z = 0
        for i in reversed(range(start, start+n)):
            z = 2*z + self.ram[i]
        return z

    def put(self, start, n, z):
        assert self.k <= start <= start+n <= self.end <= len(self.ram)
        self.writes += n
        for i in range(start, start+n):
            z, self.ram[i] = divmod(z, 2)
        assert z == 0

    def clear(self, cursor, n, meter):
        for _ in range(n):
            self.put(cursor, 1, 0)
            cursor = meter.advance(self.a, cursor, 1)
        return cursor

    def walk(self, meter):
        cursor, used = self.k, 0
        for _ in range(self.m):
            w = self.get(cursor, self.d)
            cursor = meter.advance(self.a, cursor, self.d)
            used = meter.advance(self.d, used, w)
        assert cursor == self.base
        return used

    def release(self, top):
        end, fee = reserve(self.a, self.k, self.m, self.c)
        test, scan = Columns(), Columns()
        low = test.before(self.a, end or 0, top)
        high = test.before(self.a, top, end or 0)
        if end is None or low or high:
            return False, top, fee+test.count, 0
        busy = test.before(self.d, 0, self.walk(scan))
        return not busy, top if busy else self.k, fee+test.count, scan.count

    def checked_gate(self, w):
        a, d, s = self.a, self.d, self.m.bit_length()
        meter = Columns()
        i, cursor = 0, self.k
        while meter.before(s, i, self.m):
            if not meter.before(d, 0, self.get(cursor, d)):
                break
            cursor = meter.advance(a, cursor, d)
            i = meter.advance(s, i, 1)
        used = self.walk(meter)
        req = w if w < 1 << d else 0
        positive = meter.before(d, 0, req)
        free = meter.before(s, i, self.m)
        total = meter.adc(d, used, req)
        too_big = meter.before(d+1, self.c, total)
        return positive and free and not too_big, meter.count

    def length(self, i):
        assert 0 <= i < self.m
        return self.get(self.k+i*self.d, self.d)

    def pos(self, i):
        return self.base + sum(self.length(j) for j in range(i))

    def gate(self, w):
        i = 0
        while i < self.m and self.length(i):
            i += 1
        stop = self.pos(self.m)
        return (i, stop) if w and i < self.m and stop+w <= self.end else None

    def insert(self, w, z):
        vacancy = self.gate(w)
        if vacancy is None:
            return None
        i, stop = vacancy
        start = self.pos(i)
        for j in reversed(range(start, stop)):
            self.put(j+w, 1, self.get(j, 1))
        self.put(start, w, z)
        self.put(self.k+i*self.d, self.d, w)
        return i

    def drop(self, i):
        if i >= self.m or not (w := self.length(i)):
            return False
        for j in range(self.pos(i)+w, self.pos(self.m)):
            self.put(j-w, 1, self.get(j, 1))
        self.put(self.k+i*self.d, self.d, 0)
        return True

    def read(self, i, w):
        if i >= self.m or self.length(i) != w or not w:
            return None
        return self.get(self.pos(i), w)


def boot(ram, k, m, c):
    old = bytes(ram)
    pool = Flat(ram, k, m, c)
    span = m*c.bit_length()+c
    assert pool.columns == (2*m.bit_length()+2)*len(ram).bit_length()
    assert pool.wipe_columns == pool.a*pool.writes
    if k+span > len(ram):
        assert pool.end is None and pool.probes == 0 and ram == old
    else:
        assert pool.end == k+span and pool.base == k+m*c.bit_length()
        assert pool.writes == span and pool.reads == 0
        assert ram == old[:k] + bytes(span) + old[k+span:]
    return pool


def reservation_cases():
    counts = Counter()
    for a in range(6):
        limit = 1 << a
        initial = dirty(a)
        cases = [*range(limit+2), 2**64+1]
        for k, m, c in product(cases, repeat=3):
            pool = boot(initial.copy(), k, m, c)
            counts['trials'] += 1
            if pool.end is None:
                counts['rejected'] += 1
                counts['carry'] += int(max(k, m, c) < limit)
            else:
                counts['exact'] += int(pool.end == limit-1)
                counts['oversize_zero_product'] += int(m >= limit and c == 0)
    # Exhaust the initial bit images of every bank through seven bits.
    for a in range(4):
        n = (1 << a)-1
        for x, k, m, c in product(range(1 << n), range(n+1), range(4), range(n+1)):
            boot(bytearray(bits(x, n)), k, m, c)
            counts['dirty_trials'] += 1
    return counts


def example():
    """The four commands from Section 203 at the last possible base."""
    ram = dirty(5)
    assert boot(ram, 11, 3, 9).end is None
    pool = boot(ram, 10, 3, 9)
    assert (pool.base, pool.end, pool.columns, pool.writes) == (22, 31, 30, 21)
    assert pool.wipe_columns == 105
    assert pool.insert(2, 1) == 0 and pool.insert(5, 21) == 1
    assert pool.pos(1) == 24
    before = pool.probes
    assert pool.drop(0) and pool.probes-before == 30
    assert pool.pos(1) == 22 and pool.read(1, 5) == 21
    before = pool.probes
    assert pool.insert(4, 12) == 0 and pool.probes-before == 34
    assert pool.pos(1) == 26 and pool.read(1, 5) == 21


def return_cases():
    """Try both sides of the frontier and reuse each released upper region."""
    counts = Counter()

    def check(pool, top, busy=False):
        a, m, d = pool.a, pool.m, pool.d
        image, before, writes = bytes(pool.ram), pool.reads, pool.writes
        match = pool.k+m*d+pool.c == top
        nominal = (2*m.bit_length()+4)*a + match*d
        scan = match*m*(a+d)
        ok = match and not busy
        assert pool.release(top) == (ok, pool.k if ok else top, nominal, scan)
        assert pool.reads-before == match*m*d and pool.writes == writes and pool.ram == image
        counts['miss' if not match else 'busy' if busy else 'returned'] += 1
        counts.update(nominal=nominal, scan=scan, probes=match*m*d)

    for m, c in product(range(5), range(10)):
        span = m*c.bit_length()+c
        ram = dirty((span+17).bit_length())
        outer = boot(ram, len(ram)-span-14, 3, 5)
        assert outer.insert(5, 27) == 0
        saved = bytes(ram[:outer.end])
        # The nested region ends exactly at the last representable cursor.
        for _ in range(2):
            child = boot(ram, outer.end, m, c)
            assert child.end == len(ram)
            check(outer, child.end, True)
            check(child, child.end-1)
            if m and c:
                assert child.insert(c, (1 << c)-1) == 0
                check(child, child.end, True)
                assert child.drop(0)
            check(child, child.end)
            assert ram[:outer.end] == saved and outer.read(0, 5) == 27
            counts['nested'] += 1
        assert outer.drop(0)
        check(outer, outer.end)
        check(boot(ram, len(ram), m, c+1), 0)
    check(boot(dirty(0), 0, 0, 0), 0)
    return counts


def gate_cases():
    """Exhaust fitting directory vectors, including all full and idle cases."""
    counts = Counter()
    for m, c in product(range(5), range(9)):
        s, d = m.bit_length(), c.bit_length()
        span = m*d+c
        a = span.bit_length()
        for lengths in product(range(c+1), repeat=m):
            used = sum(lengths)
            if used > c:
                continue
            ram = dirty(a)
            pool = boot(ram, len(ram)-span, m, c)
            for i, length in enumerate(lengths):
                pool.put(pool.k+i*d, d, length)
            gap = lengths.index(0) if 0 in lengths else m
            u = min(gap+1, m)
            search = (gap+1)*s + u*d + gap*(a+s)
            fee = search + m*(a+d) + d+s+d+(d+1)
            image, writes = bytes(ram), pool.writes
            for w in range((1 << d)+2):
                before = pool.reads
                ok = 0 < w and gap < m and used+w <= c
                assert pool.checked_gate(w) == (ok, fee)
                assert pool.reads-before == (u+m)*d
                assert pool.gate(w) == ((gap, pool.base+used) if ok else None)
                counts['accepted' if ok else 'rejected'] += 1
                counts['oversize'] += int(w >= 1 << d)
                counts['carry'] += int(w < 1 << d <= used+w)
            assert ram == image and pool.writes == writes
            counts['directories'] += 1
    return counts


def need(ops):
    """Length-only sizing on an unbounded set of handles."""
    live = {}
    m = c = 0
    for op in ops:
        if isinstance(op, tuple):
            w, _ = op
            if not w:
                return None
            i = min(set(range(len(live)+1)) - live.keys())
            live[i] = w
            m, c = max(m, i+1), max(c, sum(live.values()))
        else:
            live.pop(op, None)
    return m, c


def replay(pool, ops, counts):
    """Compare each step to a repacked list of words, preserving the stale tail."""
    k, m, d = pool.k, pool.m, pool.d
    live = [(0, 0)]*m
    complete = True
    for op in ops:
        image = bytes(pool.ram)
        before = pool.probes
        if isinstance(op, tuple):
            w, z = op
            gap = next((i for i, (v, _) in enumerate(live) if not v), m)
            charge = (m+min(m, gap+1))*d
            i = pool.insert(w, z)
            if w and gap < m and sum(v for v, _ in live)+w <= pool.c:
                assert i == gap
                moved = sum(v for v, _ in live[i+1:])
                charge += (i+1)*d + w + 2*moved
                live[i] = op
                counts['right_overlap'] += int(moved > w)
            else:
                assert i is None and pool.ram == image
                complete = False
        else:
            i = op
            w = live[i][0] if i < m else 0
            assert pool.drop(i) == bool(w)
            charge = (i < m)*d
            if w:
                moved = sum(v for v, _ in live[i+1:])
                charge += (i+m+1)*d + 2*moved
                live[i] = (0, 0)
                counts['left_overlap'] += int(moved > w)
        assert pool.probes-before == charge
        assert charge <= 3*m*d + 2*pool.c
        table = b''.join(bits(w, d) for w, _ in live)
        payload = b''.join(bits(z, w) for w, z in live)
        assert pool.ram == image[:k]+table+payload+image[k+len(table)+len(payload):]
        counts['edits'] += 1
        for i, (w, z) in enumerate([*live, (0, 0)]):
            for v in (w, w+1):
                before = pool.probes
                hit = w > 0 and w == v
                assert pool.read(i, v) == (z if hit else None)
                assert pool.probes-before == (i < m)*d + hit*(i*d+v)
                counts['reads'] += 1
    return complete


def histories():
    counts = Counter()
    for ops in product(((0, 0), (1, 0), (2, 3), (5, 21), 0, 1, 4), repeat=4):
        bound = need(ops)
        j, z = bound or (3, 8)
        for m, c in {(j, z), (j+1, z+1), (max(j-1, 0), z), (j, max(z-1, 0))}:
            size = m*c.bit_length()+c
            a = (size+3).bit_length()
            for k in {1, (1 << a)-1-size, (1 << a)-size}:
                pool = boot(dirty(a), k, m, c)
                ok = pool.end is not None and replay(pool, ops, counts)
                assert ok == (bound is not None and m >= j and c >= z and k+size < 1 << a)
                counts['accepted' if ok else 'rejected'] += 1
        counts['traces'] += 1
    assert counts['left_overlap'] and counts['right_overlap']
    return counts


def signed_cases():
    """Share one array across two regions, then reuse the upper region."""
    counts = Counter()
    for n, p, sparse in product(range(7), range(5), (False, True)):
        rows = [[y for y in reversed(range(n)) if y != x and
                 (not sparse or (x+2*y) % 3)]*2 for x in range(n)]
        w = width(n)
        c = w+5
        span = 3*c.bit_length()+c
        ram = dirty((2*span+3).bit_length())
        outer = boot(ram, 3, 3, c)
        assert outer.insert(2, 3) == 0
        before = outer.probes
        assert outer.gate(w)[0] == 1 and outer.probes-before == 5*outer.d
        z = pack_graph(rows, p)
        assert outer.insert(w, z) == 1
        saved = bytes(ram[:outer.end])
        for off in (1, 5):
            child = boot(ram, outer.end, 3, c)
            assert child.insert(off, 1) == 0 and child.insert(w, z) == 1
            assert child.drop(0) and child.read(1, w) == z and child.drop(1)
            assert ram[:outer.end] == saved
            counts['nested'] += 1
        tail = bytes(ram[outer.end:])
        assert outer.drop(0) and outer.insert(5, 19) == 0
        word = outer.read(1, w)
        assert word == z
        headers, data, h, d, ticket = decode(n, word)
        start, stop, (e, u), peak = ticket
        assert start == (0, 0) and stop == (e, u)
        assert h == (1 << e)-1 and d == (1 << u)-1
        lo, jobs = 0, []
        for x, y, hi in headers[:e]:
            assert lo <= hi <= u
            jobs.append((x, y, list(reversed(data[lo:hi]))))
            lo = hi
        assert lo == u and jobs == expected(n, rows, p)
        assert peak == max((1+len(xs) for _, _, xs in jobs), default=0)
        signed(rows, p, jobs, counts)
        assert outer.drop(1) and outer.read(0, 5) == 19 and outer.drop(0)
        assert ram[outer.end:] == tail
        # Start again on the old bits. The fresh call gets handle zero.
        fresh = boot(ram, 3, 3, c)
        assert fresh.gate(w)[0] == 0 and fresh.insert(w, z) == 0
        assert fresh.insert(5, 21) == 1
        assert fresh.insert(1, 1) is None
        assert not fresh.drop(3)
        assert fresh.read(0, w) == word and fresh.drop(0)
        assert fresh.probes <= span + (3+3)*(3*3*c.bit_length()+2*c)
        assert ram[outer.end:] == tail and fresh.read(1, 5) == 21
        counts['fresh'] += 1
        counts['calls'] += 1
    return counts


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    example()
    print('reservation', dict(reservation_cases()))
    print('return', dict(return_cases()))
    print('preflight', dict(gate_cases()))
    print('histories', dict(histories()))
    print('signed', dict(signed_cases()))
