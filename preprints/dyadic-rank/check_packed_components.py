"""Run the component scan and both totals in one dirty bit array.

Run with python3 -B and assertions enabled. Count bit probes separately
from arithmetic. Only the independent inspections use unmetered reads.
"""
from collections import Counter
from random import Random

from check_component import census, components
from check_controller import wide
from check_direct import adc, before
from check_peel import hosts
from check_tickets import panel
from check_twins import augment


class Column:
    def __init__(self, data, start, n, width):
        self.data, self.start, self.n, self.width = data, start, n, width
        self.end = start+n*width
        assert self.end <= len(data)
        self.probes = 0

    def bits(self, i):
        assert 0 <= i < self.n
        j = self.start+i*self.width
        return range(j, j+self.width)

    def inspect(self, i):
        return sum(self.data[j] << k for k, j in enumerate(self.bits(i)))

    def read(self, i):
        self.probes += self.width
        return self.inspect(i)

    def write(self, i, value):
        assert 0 <= value < 1 << self.width
        for k, j in enumerate(self.bits(i)):
            self.data[j] = (value >> k) & 1
            self.probes += 1


def scan(raw, data, ref, names, stats):
    n = len(raw)
    h = n.bit_length()
    banks = [Column(data, k*n*h, n, h) for k in range(4)]
    tag, head, link, size = banks
    for x in range(n):
        tag.write(x, x)
        head.write(x, x)
        link.write(x, n)
        size.write(x, 1)
    columns = 0
    for x, row in enumerate(raw):
        for y in row:
            i, j = tag.read(x), tag.read(y)
            if i == j:
                continue
            if before(h, size.read(j), size.read(i)):
                i, j = j, i
            a, b = size.read(i), size.read(j)
            assert 0 < a <= b and a+b <= n
            first, next_head = head.read(i), head.read(j)
            z = first
            for k in reversed(range(a)):
                tag.write(z, j)
                if k:
                    z = link.read(z)
                else:
                    link.write(z, next_head)
            head.write(i, n)
            head.write(j, first)
            size.write(i, 0)
            size.write(j, adc(h, a, b))
            columns += 2*h
    seen = set()
    for i in range(n):
        z = head.inspect(i)
        for _ in range(size.inspect(i)):
            assert z < n and z not in seen and tag.inspect(z) == names[z] == i
            seen.add(z)
            z = link.inspect(z)
        assert z == n
    assert len(seen) == n
    probes = sum(col.probes for col in banks)
    assert probes == (4*n+2*ref['arcs']+10*ref['joins']+2*ref['moves'])*h
    assert columns == 2*h*ref['joins']
    stats.update(ref)
    stats.update(scan_probes=probes, scan_columns=columns)
    return tag


def scatter(tag, col, values, totals, stats):
    start = tag.probes
    for x in range(tag.n):
        col.write(x, 0)
    for x, v in enumerate(values):
        i = tag.read(x)
        col.write(i, adc(col.width, col.read(i), v))
    assert all(col.inspect(i) == totals[i] for i in range(tag.n))
    probes = tag.probes-start+col.probes
    assert probes == tag.n*(tag.width+3*col.width)
    stats.update(scatter_probes=probes, scatter_columns=tag.n*col.width)


def check(raw, rng, stats):
    n = len(raw)
    h = n.bit_length()
    b = 2+3*h
    # Array-only overlay at p=2. With p=3, leave a separate
    # interval for the postorder stack and switches.
    y2 = 4*n*((n**4).bit_length()+1)
    y = 5*n*((n**5).bit_length()+1)
    room = n*(5*(n*(n-1)**2).bit_length()+1)
    need = n*(6*h+2)
    assert 4*n*h <= need <= y2 and room+need <= y
    addr = h+(5*3*h+1+(6*h+2)).bit_length()
    assert room+need < 1 << addr
    original = bytes(rng.randrange(2) for _ in range(y+11))
    full = bytearray(original)
    data = memoryview(full)[room:]
    prefix = full[:room]
    original = original[room:]
    ref = Counter()
    names = components(raw, ref)
    tickets, degrees = census(raw, names)
    tag = scan(raw, data, ref, names, stats)
    assert data[4*n*h:] == original[4*n*h:]
    e = Column(data, tag.end, n, 2*h)
    t = Column(data, e.end, n, b)
    assert t.end == need
    _, out, inc = augment(raw, [False]*n)
    left, right = panel(raw, True)[2:]
    batches = []
    for xs, ys in zip(inc, out, strict=True):
        l, r = len({left[x] for x in xs}), len({right[y] for y in ys})
        batches.append(l*r+len(xs)*r+len(ys)*l)
    tail = bytes(data[e.end:])
    scatter(tag, e, map(len, out), degrees, stats)
    assert data[e.end:] == tail
    scatter(tag, t, batches, tickets, stats)
    assert data[t.end:] == original[t.end:]
    assert all(e.inspect(i) == degrees[i] and tag.inspect(i) == names[i] for i in range(n))
    assert prefix == full[:room]
    live_bits = bytes(data[:need])
    for j in range(h+1):
        # Simulate arbitrary overwrites by the preceding survey.
        full[:room] = bytes([j % 2])*room
        assert bytes(data[:need]) == live_bits and data[need:] == original[need:]
        start = tag.probes+e.probes+t.probes
        flags = []
        for x in range(n):
            i = tag.read(x)
            limit = wide(b, e.read(i), h+2, 3 << j)
            flags.append(before(b, limit, t.read(i)))
        assert flags == [tickets[i] > (3 << j)*degrees[i] for i in names]
        probes = tag.probes+e.probes+t.probes-start
        assert probes == need
        live = {flags[x] for x in range(n) if raw[x]}
        stats.update(thresholds=1, live=len(live) == 2, test_probes=probes,
                     test_columns=n*(2*b*(h+2)+b))
    assert not any(flags)
    stats.update(prefixes=1, addresses=room+need, overlays=h+1)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    rng = Random(182900)
    totals = Counter()
    for limit, symmetric in ((4, False), (5, True)):
        for graph in hosts(limit, symmetric, rng):
            check(graph, rng, totals)
    print('small', dict(totals))
    totals = Counter()
    for k in range(1, 9):
        # Merge lists of equal size at every level.
        n = 1 << k
        graph = [[x-(1 << j) for j in range(k) if (x+1) % (2 << j) == 0] for x in range(n)]
        moves = totals['moves']
        check(graph, rng, totals)
        assert totals['moves']-moves == k*n//2
    for m in range(3, 36):
        # A multipartite component and a noisy directed path.
        graph = [[y for y in range(m) if x % 3 != y % 3] for x in range(m)]
        graph.extend([x+1]*rng.randint(1, 5) for x in range(m, 2*m-1))
        check(graph+[[]], rng, totals)
    assert totals['live'] and totals['repeated_moves']
    print('larger', dict(totals))
