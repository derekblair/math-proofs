"""Bounded bit-bank checks with synthetic records and packed graph jobs."""
from collections import Counter
from itertools import product

from check_pages import costs, decode, encode, fill, width
from check_destination import expected
from check_pool import signed
from check_reservation import Sweep
from check_slab import Slab, bits


def fixed(n, m):
    """Build the exact zero bank, then check the three boot fields."""
    w, size, _, _ = costs(n, m)
    d, addr = m.bit_length(), size.bit_length()
    assert size < 1 << addr
    bank = bytearray()
    charge = 2*addr+1 + addr
    while True:
        charge += addr+1
        if len(bank) == size:
            break
        bank.append(0)
        charge += addr+2 + addr
    assert charge == fill(addr, 1, size)
    slab = Slab(n, m, 0, bank)
    assert slab.boot() == size and (slab.reads, slab.writes) == (0, size)
    assert slab.mem == bytes(m*w) + b''.join(bits(i, d) for i in range(m)) + bytes(d)
    assert slab.retire(size) == 0


class Growing:
    def __init__(self, w):
        self.stride = w+1
        self.mem = bytearray()
        self.count = self.probes = self.pushes = 0

    def live(self, i):
        if i >= self.count:
            return False
        self.probes += 1
        return bool(self.mem[i*self.stride])

    def claim(self, word):
        i = 0
        while self.live(i):
            i += 1
        if i == self.count:
            self.mem.extend(bytes(self.stride))
            self.pushes += self.stride
            self.count += 1
        base = i*self.stride
        for k in range(1, self.stride):
            self.mem[base+k] = word & 1
            word >>= 1
            self.probes += 1
        assert word == 0
        self.mem[base] = 1
        self.probes += 1
        return i

    def drop(self, i):
        if not self.live(i):
            return False
        self.mem[i*self.stride] = 0
        self.probes += 1
        return True

    def read(self, i):
        if not self.live(i):
            return None
        z = 0
        for k in range(self.stride-1, 0, -1):
            z = 2*z + self.mem[i*self.stride+k]
            self.probes += 1
        return z


def requests(n):
    e, u = n*n, n**3
    zero = (0, 0)
    empty = (((0, 0, 0),)*e, (0,)*u, 0, 0, (zero, zero, zero, 0))
    full = (tuple((x, y, (x*n+y+1)*n) for x, y in product(range(n), repeat=2)),
            tuple(j % n for j in range(u)), (1 << e)-1, (1 << u)-1,
            (zero, (e, u), (e, u), n+1 if n else 0))
    return empty, full


def exercise(n, choices, stats):
    """Visit each command prefix once. The oracle holds pages by handle."""
    w = width(n)
    pages = requests(n)
    words = [encode(n, page) for page in pages]
    a = Growing(w)

    def visit(depth, live, stale, peak):
        if depth == len(choices):
            stats['traces'] += 1
            return
        for op in choices[depth]:
            saved = a.mem.copy()
            current, payloads = live.copy(), stale.copy()
            a.probes = a.pushes = 0
            if op in ('empty', 'full'):
                j = int(op == 'full')
                i = min(set(range(peak+1)) - current.keys())
                assert a.claim(words[j]) == i
                scan = min(i+1, peak)
                assert a.probes == scan + w+1
                assert a.pushes == (w+1 if len(current) == peak else 0)
                current[i] = j
                payloads[i] = words[j]
                stats['growth' if i == peak else 'reuse'] += 1
                stats['scan'] += scan
            else:
                hit = op in current
                assert a.drop(op) == hit
                assert a.probes == int(op < peak) + int(hit) and a.pushes == 0
                current.pop(op, None)
                stats['drops' if hit else 'idle' if op < peak else 'outside'] += 1
            high = max(peak, len(current))
            assert a.count == high and len(a.mem) == high*(w+1)
            image = b''.join(bits(2*payloads[i]+int(i in current), w+1) for i in range(high))
            assert a.mem == image
            stats['images'] += 1
            for i in range(high+1):
                a.probes = 0
                z = a.read(i)
                if i in current:
                    assert a.probes == w+1 and decode(n, z) == pages[current[i]]
                    stats['reads'] += 1
                else:
                    assert a.probes == int(i < high) and z is None
                    stats['guarded'] += 1
            visit(depth+1, current, payloads, high)
            a.mem, a.count = saved, peak

    visit(0, {}, {}, 0)


def lookup(directory, n):
    a = Growing(width(n))
    for k, count, bank in directory:
        if k == n:
            a.count, a.mem = count, bank.copy()
            break
    return a


def save(directory, n, a):
    tail = [row for row in directory if row[0] != n]
    return [(n, a.count, a.mem)] + tail if a.count or a.mem else tail


def projection(n, stream):
    """Replay one order alone with a set of handles and integer payloads."""
    words = [encode(n, page) for page in requests(n)]
    live, stale = set(), {}
    peak = 0
    for k, op in stream:
        if k != n:
            continue
        if isinstance(op, str):
            reply = min(set(range(peak+1)) - live)
            live.add(reply)
            stale[reply] = words[op == 'full']
            peak = max(peak, len(live))
        else:
            reply = op in live
            live.discard(op)
        image = b''.join(bits(2*stale[i]+int(i in live), width(n)+1) for i in range(peak))
        yield reply, peak, image, {i: stale[i] for i in live}


def mixed(stream, stats):
    directory = []
    orders = {n for n, _ in stream}
    expected = {n: projection(n, stream) for n in orders}
    states = {n: (0, b'', {}) for n in orders}
    for n, op in stream:
        a = lookup(directory, n)
        reply, count, image, live = next(expected[n])
        if isinstance(op, str):
            assert a.claim(encode(n, requests(n)[op == 'full'])) == reply
            if count > states[n][0] and any(states[k][2] for k in orders if k != n):
                stats['growth_with_other_live'] += 1
        else:
            if not a.count:
                stats['absent_drops'] += 1
            assert a.drop(op) == reply
        directory = save(directory, n, a)
        states[n] = count, image, live
        keys = [row[0] for row in directory]
        assert len(keys) == len(set(keys))
        assert set(keys) == {k for k in orders if states[k][0]}
        for k, (peak, bank, held) in states.items():
            b = lookup(directory, k)
            assert b.count == peak and b.mem == bank
            for i, z in held.items():
                assert b.read(i) == z
                if k != n:
                    stats['other_reads'] += 1
                    if i in live:
                        stats['shared_index'] += 1
        stats['steps'] += 1
    stats['traces'] += 1


def pack_graph(rows, p):
    n = len(rows)
    g = n.bit_length()
    sweep = Sweep(n, rows if p else None, p)
    count = sweep.measure()
    headers, data = [0]*(n*n), [0]*(n**3)
    e, u, peak = sweep.replay(headers, data)
    assert (e, u) == count
    fields = []
    for word in headers:
        pair, end = divmod(word, 1 << (3*g))
        fields.append((*divmod(pair, 1 << g), end))
    return encode(n, (fields, data, (1 << e)-1, (1 << u)-1, ((0, 0), count, count, peak)))


def signed_calls():
    """Hold graphs of different orders through growth and non-stack reuse."""
    directory, pending, stats = [], {}, Counter()

    def finish(n, i):
        rows, p = pending.pop((n, i))
        bank = lookup(directory, n)
        headers, data, h, d, ticket = decode(n, bank.read(i))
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
        signed(rows, p, jobs, stats)
        assert bank.drop(i) and bank.read(i) is None
        stats.update(calls=1, empty=int(not jobs))
        return save(directory, n, bank)

    for p, sparse, n in product(range(5), (False, True), range(7)):
        rows = [[y for y in reversed(range(n)) if y != x and
                 (not sparse or (x+2*y) % 3)]*2 for x in range(n)]
        bank = lookup(directory, n)
        i = bank.claim(pack_graph(rows, p))
        assert (n, i) not in pending
        pending[n, i] = rows, p
        directory = save(directory, n, bank)
        if sparse:
            directory = finish(n, p)
    for n, i in reversed(list(pending)):
        directory = finish(n, i)
    assert not pending
    return stats


if __name__ == '__main__':
    assert __debug__
    stats = Counter()
    for n, m in product(range(6), range(10)):
        fixed(n, m)
        stats['fixed'] += 1
    for n in range(3):
        exercise(n, [('empty', 'full', 0, 1, 8)]*5, stats)
    # Keep the odd handles live across releases and hole reuse, then grow again.
    stream = ['full']*16 + list(range(14, -1, -2)) + ['empty']*9 + list(range(17))
    exercise(5, [(op,) for op in stream], stats)
    print(dict(stats))
    directory_stats = Counter()
    commands = product((0, 2), ('empty', 'full', 0))
    for trace in product(commands, repeat=4):
        mixed(trace, directory_stats)
    mixed([(5, 7), (2, 'full'), (0, 'empty'), (5, 'full'), (2, 'empty'),
           (5, 0), (2, 0), (5, 'empty'), (2, 'full'), (2, 1), (0, 0), (5, 0),
           (2, 0), (7, 0)], directory_stats)
    print('mixed', dict(directory_stats))
    print('signed', dict(signed_calls()))
