"""Bounded relocation checks for variable-width words in two fixed bit banks."""
from collections import Counter
from itertools import product

from check_destination import expected
from check_pages import decode, width
from check_pool import signed
from check_slab import bits
from check_supply import pack_graph


class Compact:
    def __init__(self, capacity, slots):
        self.m, self.d = slots, capacity.bit_length()
        self.table = bytearray(self.d*slots)
        self.data = bytearray(capacity)
        self.probes = 0

    def length(self, i):
        assert 0 <= i < self.m
        return sum(self.table[i*self.d+j] << j for j in range(self.d))

    def set_length(self, i, w):
        assert 0 <= i < self.m and 0 <= w < 1 << self.d
        for j in range(self.d):
            self.table[i*self.d+j] = (w >> j) & 1

    def offset(self, i):
        return sum(self.length(j) for j in range(i))

    def move(self, src, dst, count):
        assert 0 <= count and 0 <= min(src, dst) <= max(src, dst) <= len(self.data)-count
        order = range(count-1, -1, -1) if src < dst else range(count)
        for j in order:
            self.data[dst+j] = self.data[src+j]
            self.probes += 2

    def claim(self, w, x):
        assert 0 <= x < 1 << w
        i = 0
        while i < self.m and self.length(i):
            i += 1
        end = self.offset(self.m)
        if not w or i == self.m or end+w > len(self.data):
            return None
        pos = self.offset(i)
        self.move(pos, pos+w, end-pos)
        for j in range(w):
            self.data[pos+j] = (x >> j) & 1
        self.set_length(i, w)
        return i

    def drop(self, i):
        if i >= self.m or not (w := self.length(i)):
            return False
        pos = self.offset(i)
        self.move(pos+w, pos, self.offset(self.m)-pos-w)
        self.set_length(i, 0)
        return True

    def read(self, i, w):
        if not w or i >= self.m or self.length(i) != w:
            return None
        pos = self.offset(i)
        return sum(self.data[pos+j] << j for j in range(w))


def explore(capacity, slots, stats):
    """Exhaust reachable images. The reference repacks an ordered tuple of words."""
    bank = Compact(capacity, slots)
    vacant = (0, 0)
    start = ((vacant,)*slots, bytes(capacity))
    todo, seen = [(start, bytes(slots*bank.d))], {start}
    words = [(w, x) for w in range(4) for x in range(1 << w)]
    while todo:
        (live, image), table = todo.pop()
        stats['states'] += 1
        bank.table[:], bank.data[:] = table, image
        used = sum(w for w, _ in live)
        assert used <= capacity and bank.offset(slots) == used
        for i, w in product(range(slots+1), range(5)):
            hit = i < slots and w > 0 and live[i][0] == w
            assert bank.read(i, w) == (live[i][1] if hit else None)
            stats['reads' if hit else 'guarded'] += 1
        for op in [*words, *range(slots+1)]:
            bank.table[:], bank.data[:] = table, image
            bank.probes = 0
            new = list(live)
            moved = 0
            if isinstance(op, tuple):
                w, x = op
                reply = bank.claim(w, x)
                if not w or vacant not in live or used+w > capacity:
                    assert reply is None
                    stats['zero' if not w else 'full' if vacant not in live else 'short'] += 1
                else:
                    i = live.index(vacant)
                    assert reply == i
                    new[i] = (w, x)
                    moved = sum(k for k, _ in live[i+1:])
                    stats['inserts'] += 1
                    stats['exact_fit'] += int(used+w == capacity)
                    direction = 'right'
            else:
                i = op
                hit = i < slots and live[i] != vacant
                assert bank.drop(i) == hit
                if hit:
                    w = live[i][0]
                    new[i] = vacant
                    moved = sum(k for k, _ in live[i+1:])
                    stats['drops'] += 1
                    direction = 'left'
                else:
                    stats['idle' if i < slots else 'outside'] += 1
            assert bank.probes == 2*moved
            if moved:
                stats[direction] += 1
                stats[direction+'_overlap'] += int(moved > w)
                stats[direction+'_adjacent'] += int(moved == w)
            prefix = b''.join(bits(x, w) for w, x in new)
            expected_data = prefix + image[len(prefix):]
            expected_table = b''.join(bits(w, bank.d) for w, _ in new)
            assert bank.data == expected_data and bank.table == expected_table
            stats.update(edges=1, moved=moved)
            state = (tuple(new), expected_data)
            if state not in seen:
                seen.add(state)
                todo.append((state, expected_table))


def graph_calls():
    """Hold slot 1 while slot 0 first disappears and then changes graph order."""
    stats = Counter()
    for p, sparse, n in product(range(5), (False, True), range(7)):
        a, b = (n+2) % 7, (n+4) % 7
        cap = width(n) + max(width(a), width(b))
        bank = Compact(cap, 3)

        def start(k, i):
            rows = [[y for y in reversed(range(k)) if y != x and
                     (not sparse or (x+2*y) % 3)]*2 for x in range(k)]
            assert bank.claim(width(k), pack_graph(rows, p)) == i
            return rows

        def finish(rows, i):
            k = len(rows)
            headers, data, h, d, ticket = decode(k, bank.read(i, width(k)))
            first, stop, (e, u), peak = ticket
            assert first == (0, 0) and stop == (e, u)
            assert h == (1 << e)-1 and d == (1 << u)-1
            lo, jobs = 0, []
            for x, y, hi in headers[:e]:
                assert lo <= hi <= u
                jobs.append((x, y, list(reversed(data[lo:hi]))))
                lo = hi
            assert lo == u and jobs == expected(k, rows, p)
            assert peak == max((1+len(xs) for _, _, xs in jobs), default=0)
            signed(rows, p, jobs, stats)
            assert bank.drop(i) and bank.read(i, width(k)) is None
            stats.update(calls=1, empty=int(not jobs))

        first, held = start(a, 0), start(n, 1)
        original = bank.read(1, width(n))
        assert original == pack_graph(held, p)
        finish(first, 0)
        assert bank.read(1, width(n)) == original
        replacement = start(b, 0)
        assert bank.probes == 4*width(n)
        assert bank.read(1, width(n)) == original and bank.read(0, width(a)) is None
        finish(held, 1)
        finish(replacement, 0)
        assert bank.offset(3) == 0
        stats.update(held=1, moved=2*width(n))
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    counts = Counter()
    for c, m in product(range(7), range(4)):
        explore(c, m, counts)
    assert all(counts[k] for k in ('zero', 'full', 'short', 'idle', 'outside', 'exact_fit',
                                   'right_overlap', 'left_overlap', 'right_adjacent', 'left_adjacent'))
    print('reachable', dict(counts))
    print('signed', dict(graph_calls()))
