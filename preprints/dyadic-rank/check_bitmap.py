"""Small first-fit checks and interleaved signed queries on dirty banks."""
from collections import Counter
from itertools import product
from random import Random

from check_destination import expected
from check_pool import Pool, bump, signed
from check_reservation import Sweep, advance


def search(width, bits, k):
    """Scan one bit at a time and check against all possible starts."""
    b = i = fee = 0
    fee += 2*width
    while True:
        z, cost = bump(width, b, k, len(bits))
        fee += cost+1 + width+1
        if z is None or i == z:
            break
        assert b <= i < z <= len(bits)
        busy = bits[i]
        i = advance(width, i, 1)
        if busy:
            b = i
        fee += width+2 + 1 + width + width
    answer = None if z is None else b
    first = next((j for j in range(len(bits)-k+1) if not any(bits[j:j+k])), None)
    assert answer == first
    assert answer is None or answer+k == i
    assert fee == i*(6*width+6) + 5*width+3
    assert i <= min(len(bits), (sum(bits)+1)*k)
    assert (sum(bits)+1)*k > len(bits) or answer is not None
    return answer, i


def paint(width, bits, b, z, v):
    i, fee = b, 0
    while i < z:
        assert bits[i] != v
        bits[i] = v
        i = advance(width, i, 1)
        fee += width+1 + width+2 + width
    fee += width+1
    assert fee == (z-b)*(3*width+3) + width+1
    return fee


def tariff(n, m, stops, counts):
    g = n.bit_length()
    ticket = 1+15*g+(n+1).bit_length()
    total = 5*(ticket+m.bit_length()+1)+3
    for w, r, k in zip((2*g, 3*g), stops, counts):
        total += r*(6*w+6)+5*w+3 + 2*(k*(3*w+3)+w+1)
    return total


def ports():
    stats = Counter()
    for cap in range(10):
        width = cap.bit_length()
        for bits in product((False, True), repeat=cap):
            for k in range(1 << width):
                b, r = search(width, bits, k)
                stats.update(cases=1, probes=r, success=int(b is not None))
                if b is None:
                    stats['fragmented'] += int(cap-sum(bits) >= k)
                    continue
                v = list(bits)
                paint(width, v, b, b+k, True)
                assert v == list(bits[:b]) + [True]*k + list(bits[b+k:])
                paint(width, v, b, b+k, False)
                assert tuple(v) == bits
    print('single bank', dict(stats))


class Heap:
    def __init__(self, n, caps, m):
        self.n = n
        self.pool = Pool(n, (0, 0), caps)
        self.bits = [[False]*c for c in caps]
        self.widths = (2*n.bit_length(), 3*n.bit_length())
        self.book = [None]*m
        self.live = {}  # Independent query history for the oracle.

    def snapshot(self):
        return (self.pool.heads[:], self.pool.data[:], *[v[:] for v in self.bits], self.book[:])

    def validate(self, stats, pins=False):
        owners = [[0]*len(v) for v in self.bits]
        for j, ticket in enumerate(self.book):
            assert (ticket is None) == (j not in self.live)
            if ticket is None:
                continue
            base, stop, need, peak = ticket
            for lo, hi, k, bank in zip(base, stop, need, owners):
                assert lo+k == hi <= len(bank)
                for i in range(lo, hi):
                    bank[i] += 1
            rows, p = self.live[j]
            self.pool.top = stop
            jobs = self.pool.read(base)
            assert jobs == expected(self.n, rows, p)
            assert peak == max((len(xs)+1 for _, _, xs in jobs), default=0)
            stats.update(reads=1, offset=int(any(base)))
            if pins:
                signed(rows, p, jobs, stats)
                stats['signed'] += 1
        assert owners == self.bits

    def acquire(self, j, rows, p, stats):
        before = self.snapshot()
        sweep = Sweep(self.n, rows if p else None, p)
        need = sweep.measure()
        probes = [search(w, v, k) for w, v, k in zip(self.widths, self.bits, need)]
        base, stop = zip(*probes)
        if j >= len(self.book) or self.book[j] is not None or None in base:
            assert self.snapshot() == before and sweep.scans == 1 and not sweep.reads
            stats['rejected'] += 1
            return False
        g = self.pool.g
        h, d = base
        peak = 0
        for x, y, size, link in (sweep.retained() if need[0] else ()):
            peak = max(peak, advance((self.n+1).bit_length(), size, 1))
            if size:
                tag, pos, used = link
                for _ in range(size):
                    assert pos < used and d < stop[1]
                    mark, self.pool.data[d], pos = sweep.nodes[pos]
                    assert mark is tag
                    d = advance(3*g, d, 1)
                    sweep.reads += 1
            assert h < stop[0]
            self.pool.heads[h] = ((x << g | y) << (3*g)) | d
            h = advance(2*g, h, 1)
        assert (h, d) == stop and sweep.reads == need[1] and sweep.scans == 1+int(need[0] > 0)
        reach = [min(len(v), (sum(v)+1)*k) for v, k in zip(self.bits, need)]
        m, caps = len(self.book), [len(v) for v in self.bits]
        price = tariff(self.n, m, stop, need)
        ceiling = tariff(self.n, m, reach, need)
        assert price <= ceiling <= tariff(self.n, m, caps, caps)
        stats['below_ceiling'] += int(price < ceiling)
        for w, v, lo, hi in zip(self.widths, self.bits, base, stop):
            paint(w, v, lo, hi, True)
        for bank, old, lo, hi in zip((self.pool.heads, self.pool.data), before, base, stop):
            assert bank[:lo] == old[:lo] and bank[hi:] == old[hi:]
        self.book[j] = base, stop, need, peak
        self.live[j] = rows, p
        stats['acquired'] += 1
        return True

    def release(self, j, stats):
        before = self.snapshot()
        if j >= len(self.book) or self.book[j] is None:
            assert self.snapshot() == before
            stats['invalid_free'] += 1
            return False
        base, stop, need, _ = self.book[j]
        for w, v, lo, hi, k in zip(self.widths, self.bits, base, stop, need):
            paint(w, v, lo, hi, False)
            assert search(w, v, k)[0] <= lo
        self.book[j] = None
        stats.update(released=1, out_of_order=int(j != next(reversed(self.live))))
        del self.live[j]
        assert self.snapshot()[:2] == before[:2]
        return True


def main():
    ports()
    stats = Counter()
    two = [[1, 2, 1], [4], [4], [], []]
    three = [[1, 2, 3, 1], [4], [4], [4], []]
    heap = Heap(5, (3, 7), 4)
    for j, rows in enumerate([two, three, two]):
        assert heap.acquire(j, rows, 2, stats)
    heap.validate(stats, True)
    for j in (0, 2):
        assert heap.release(j, stats)
        assert not heap.release(j, stats)
    assert heap.bits[1] == [0, 0, 1, 1, 1, 0, 0]
    assert not heap.acquire(3, three, 2, stats)
    assert heap.acquire(3, two, 2, stats)
    assert heap.book[3][0] == (0, 0)
    assert heap.release(1, stats)
    assert heap.acquire(0, three, 2, stats)
    heap.validate(stats, True)
    print('fragmented example', heap.book[0], heap.book[3])
    assert heap.release(3, stats) and heap.release(0, stats)

    # The first header hole can lie before an older directory while
    # the first image hole lies after that directory's images.
    heap = Heap(5, (21, 5), 3)
    assert heap.acquire(0, two, 0, stats)
    assert heap.acquire(1, two, 2, stats)
    assert heap.release(0, stats)
    assert heap.acquire(2, three, 2, stats)
    assert heap.book[1][0] == (20, 0) and heap.book[2][0] == (0, 2)
    heap.validate(stats, True)
    print('crossed bases, tariff', heap.book[1], heap.book[2], tariff(5, 3, (1, 5), (1, 3)))
    assert heap.release(1, stats) and heap.release(2, stats)

    rng = Random(18270)
    for n, caps in [(0, (0, 0)), (1, (1, 2)), (5, (3, 7)), (5, (23, 10)), (5, (45, 121))]:
        heap = Heap(n, caps, 5)
        hosts = [[[] for _ in range(n)]]
        if n == 5:
            hosts.extend([two, three, [[y for y in range(n) if y != x]*2 for x in range(n)]])
        empty = heap.snapshot()[2:]
        for step in range(240):
            j = rng.randrange(6)
            if rng.randrange(5) < 2:
                heap.release(j, stats)
            else:
                heap.acquire(j, rng.choice(hosts), rng.randrange(5), stats)
            heap.validate(stats, step % 11 == 0)
        for j in list(heap.live):
            assert heap.release(j, stats)
        assert heap.snapshot()[2:] == empty
    assert stats['out_of_order'] and stats['offset'] and stats['nonzero']
    assert stats['released'] == stats['acquired']
    print('interleaved', dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
