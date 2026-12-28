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
        self.other = 0

    def length(self, i):
        assert 0 <= i < self.m
        self.other += self.d
        return sum(self.table[i*self.d+j] << j for j in range(self.d))

    def set_length(self, i, w):
        assert 0 <= i < self.m and 0 <= w < 1 << self.d
        self.other += self.d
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

    def gate(self, w):
        i = 0
        while i < self.m and self.length(i):
            i += 1
        end = self.offset(self.m)
        if not w or i == self.m or end+w > len(self.data):
            return None
        return i, end

    def claim(self, w, x):
        assert 0 <= x < 1 << w
        available = self.gate(w)
        if available is None:
            return None
        i, end = available
        pos = self.offset(i)
        self.move(pos, pos+w, end-pos)
        self.other += w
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
        if i >= self.m or self.length(i) != w or not w:
            return None
        pos = self.offset(i)
        self.other += w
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
            bank.other = 0
            assert bank.read(i, w) == (live[i][1] if hit else None)
            assert bank.other == (i < slots)*bank.d + hit*(i*bank.d+w)
            stats['reads' if hit else 'guarded'] += 1
        for op in [*words, *range(slots+1)]:
            bank.table[:], bank.data[:] = table, image
            bank.probes = bank.other = 0
            new = list(live)
            moved = 0
            if isinstance(op, tuple):
                w, x = op
                reply = bank.claim(w, x)
                gap = live.index(vacant) if vacant in live else slots
                other = (min(gap+1, slots)+slots)*bank.d
                if not w or vacant not in live or used+w > capacity:
                    assert reply is None
                    stats['zero' if not w else 'full' if vacant not in live else 'short'] += 1
                else:
                    i = live.index(vacant)
                    assert reply == i
                    other += (i+1)*bank.d+w
                    new[i] = (w, x)
                    moved = sum(k for k, _ in live[i+1:])
                    stats['inserts'] += 1
                    stats['exact_fit'] += int(used+w == capacity)
                    direction = 'right'
            else:
                i = op
                hit = i < slots and live[i] != vacant
                assert bank.drop(i) == hit
                other = (i < slots)*bank.d + hit*(i+slots+1)*bank.d
                if hit:
                    w = live[i][0]
                    new[i] = vacant
                    moved = sum(k for k, _ in live[i+1:])
                    stats['drops'] += 1
                    direction = 'left'
                else:
                    stats['idle' if i < slots else 'outside'] += 1
            assert bank.probes == 2*moved
            assert bank.other == other
            if moved:
                stats[direction] += 1
                stats[direction+'_overlap'] += int(moved > w)
                stats[direction+'_adjacent'] += int(moved == w)
            prefix = b''.join(bits(x, w) for w, x in new)
            expected_data = prefix + image[len(prefix):]
            expected_table = b''.join(bits(w, bank.d) for w, _ in new)
            assert bank.data == expected_data and bank.table == expected_table
            stats.update(edges=1, moved=moved, other=other)
            state = (tuple(new), expected_data)
            if state not in seen:
                seen.add(state)
                todo.append((state, expected_table))


def sizing():
    """Positive widths are puts. Nonpositive codes drop the negated index."""
    stats = Counter()
    for ops in product((1, 2, 5, 0, -1, -3), repeat=4):
        lengths = {}
        m = c = 0
        for code in ops:
            if code > 0:
                i = next(j for j in range(len(lengths)+1) if j not in lengths)
                lengths[i] = code
                m = max(m, i+1)
                c = max(c, sum(lengths.values()))
            else:
                lengths.pop(-code, None)
        stats['traces'] += 1
        for slots, capacity in {(m, c), (m+1, c+1), (max(0, m-1), c), (m, max(0, c-1))}:
            bank = Compact(capacity, slots)
            for code in ops:
                if code > 0:
                    if bank.claim(code, 1) is None:
                        assert m > slots or c > capacity
                        stats['rejected'] += 1
                        break
                else:
                    bank.drop(-code)
            else:
                assert m <= slots and c <= capacity
                assert bank.offset(slots) == sum(lengths.values())
                stats['accepted'] += 1
    return stats


def carries():
    """Check the D-bit addition followed by a D+1-bit comparison."""
    stats = Counter()
    for cap in range(64):
        d = cap.bit_length()
        for used, w in product(range(cap+1), range(1 << d)):
            carry, word = 0, 0
            for j in range(d):
                carry, bit = divmod((used >> j & 1) + (w >> j & 1) + carry, 2)
                word |= bit << j
            total = word + (carry << d)
            assert total == used+w
            test = cap + ((1 << (d+1))-1-total) + 1
            assert (test >= 1 << (d+1)) == (used+w <= cap)
            stats.update(pairs=1, carry=carry, wrap_error=int(word <= cap < total))
    return stats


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
            # The signed wrapper makes a separate capacity test before packing.
            before = bank.other
            assert bank.gate(width(k))[0] == i
            assert bank.other-before == (i+1+bank.m)*bank.d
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
    print('sizing', dict(sizing()))
    print('capacity comparison', dict(carries()))
    print('signed', dict(graph_calls()))
