"""Bounded postorder stack checks. Run with python3 -B and assertions enabled."""
from collections import Counter
from itertools import permutations, product
from random import Random

from check_archive import c
from check_choice import choose
from check_fusion import volume


class Stack:
    """One byte per bit. The head may stand on the end marker."""
    def __init__(self, cells):
        self.cells = bytearray(cells)
        self.head = self.cost = self.peak = 0

    def move(self, delta):
        self.head += delta
        assert 0 <= self.head <= len(self.cells)
        self.cost += abs(delta)

    def probe(self, size):
        while self.head < size and self.head < len(self.cells):
            self.cost += 1
            self.move(1)
        ok = self.head == size
        self.cost += 1
        self.move(-self.head)
        return ok

    def park(self, row, width):
        start = self.head
        for x in row:
            assert 0 <= x < 1 << width
            for i in range(width):
                self.cells[self.head] = (x >> i) & 1
                self.cost += 1
                self.move(1)
        self.peak = max(self.peak, self.head)
        self.move(start-self.head)  # End of stamp.
        self.move(len(row)*width)  # Descend to the free suffix.

    def reload(self, count, width):
        self.move(-count*width)
        row = []
        for _ in range(count):
            x = 0
            for i in range(width):
                x |= self.cells[self.head] << i
                self.cost += 1
                self.move(1)
            row.append(x)
        self.move(-count*width)
        return row


def compute(tree, k, t, tape):
    if tree is None:
        return [min(t, 1)]*(k+1)
    b, left, right = tree
    start, width = tape.head, t.bit_length()
    tape.park(compute(left, k, t, tape), width)
    # Only the cells under the parked prefix carry the left result.
    y = compute(right, k, t, tape)
    x = tape.reload(k+1, width)
    assert tape.head == start
    out = []
    for a in range(k+1):
        j = max(0, a-1)
        factor = b**(a if j else 0)
        out.append(min(t, max(x[a]+y[a], factor*(x[j]+y[j]))))
    return out


def exact(tree, k):
    """Unbounded recurrence with no split at arity zero or one."""
    if tree is None:
        return [1]*(k+1)
    b, left, right = tree
    sums = [x+y for x, y in zip(exact(left, k), exact(right, k), strict=True)]
    return sums[:2] + [max(sums[i], b**i*sums[i-1]) for i in range(2, k+1)]


def check(tree, d, k, t, rng, stats):
    row = (k+1)*t.bit_length()
    size = d*row
    target = exact(tree, k)
    dirty = bytes(rng.getrandbits(1) for _ in range(size+17))
    stats.update(cases=1, empty_row=t == 0, leaf=d == 0, clipped=target[k] > t,
                 ties=target[k] == t, below=target[k] < t)
    for m in sorted({0, size//2, max(0, size-1), size, len(dirty)}):
        original = dirty[:m]
        tape = Stack(original)
        ok = tape.probe(size)
        assert ok == (size <= m) and tape.cells == original and tape.head == 0
        assert tape.cost == 3*min(size, m)+1
        if not ok:
            stats['short'] += 1
            continue
        got = compute(tree, k, t, tape)
        assert got == [min(t, x) for x in target]
        assert (got[k] == t) == (t <= target[k])
        assert len(tape.cells) == m and tape.cells[size:] == original[size:]
        assert tape.head == 0 and tape.peak == size
        forks = (1 << d)-1
        assert tape.cost == 3*size+1+8*row*forks
        stats.update(fits=1, exact_fits=m == size, forks=forks, checks=k+1,
                     overwritten=tape.cells != original)
    return got[k], target[k]


def host(raw, order, p, rng, stats):
    k, d = p+2, c(len(raw))
    rows = [[1]*len(raw) for _ in range(k)]
    kept, walk, t, mass, _ = choose(raw, order, rows, Counter())

    def tree(vs, depth):
        if not depth:
            return None
        s, u = vs[:len(vs)//2], vs[len(vs)//2:]
        colors = {frozenset()}
        for a, b in ((s, u), (u, s)):
            colors.update(frozenset(kept[x]).intersection(b) for x in a)
        return len(colors), tree(s, depth-1), tree(u, depth-1)

    score, full = check(tree(order, d), d, k, t, rng, stats)
    assert full == mass and (score == t) == walk
    v = volume(raw)
    route = 'rectangle' if v <= score else 'walk' if score == t else 'keyed'
    counts = (v, t, mass)
    assert route == ('rectangle', 'walk', 'keyed')[counts.index(min(counts))]
    stats.update([route])
    stats.update(hosts=1, trimmed=raw != kept, host_ties=t == mass)


def tests():
    rng, stats = Random(182850), Counter()

    def shape(d):
        return (rng.randrange(1, 8), shape(d-1), shape(d-1)) if d else None

    for d, k, t in product(range(6), (0, 1, 2, 5, 8), (0, 1, 2, 3, 4, 7, 8, 15, 16, 255, 256)):
        check(shape(d), d, k, t, rng, stats)
    for n in range(5):
        order = tuple(reversed(range(n)))
        arcs = list(permutations(order, 2))
        for mask in range(1 << len(arcs)):
            raw = [[] for _ in order]
            for i, (x, y) in enumerate(arcs):
                if mask >> i & 1:
                    raw[x].extend([y]*(1+i % 3))
            host(raw, order, 1, rng, stats)
    # Force both sides of the walk comparison and an exact positive tie.
    for side in (35, 36, 37):
        order = tuple(range(128))
        a, b = order[:side], order[64:64+side]
        raw = [list(b if x in a else a if x in b else ()) for x in order]
        host(raw, order, 4, rng, stats)
    # A matching on the other vertices keeps the original rectangle expensive.
    order = tuple(range(216))
    a, b = order[:54], order[108:162]
    raw = [list(b if x in a else a if x in b else (x ^ 1,)) for x in order]
    host(raw, order, 3, rng, stats)
    assert all(stats[key] for key in ('short', 'overwritten', 'rectangle', 'walk',
                                      'keyed', 'host_ties', 'trimmed'))
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('postorder stack', dict(tests()))
