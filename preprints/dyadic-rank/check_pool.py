"""Small independent checks for scoped packing at nonzero bank offsets."""
from collections import Counter
from itertools import permutations, product
from math import prod

from check_destination import expected
from check_reservation import Sweep, advance, charges


def bump(width, base, count, cap):
    mask = (1 << width) - 1
    carry, end = divmod(base + count, mask+1)
    short = cap + (mask ^ end) + 1 < mask+1
    return (None if carry or short else end), 2*width+1


def check_words():
    tests = overflow = 0
    for width in range(6):
        for cap in range(1 << width):
            for base, count in product(range(cap+1), range(1 << width)):
                end, cost = bump(width, base, count, cap)
                assert end == (base+count if base+count <= cap else None)
                assert cost == 2*width+1
                tests += 1
                overflow += int(base+count >= 1 << width)
    print("word cases, carries", tests, overflow)


def demand(rows, plan):
    """A plan is a sequence of (arity, inner plan) pairs."""
    h = d = 0
    for p, inner in plan:
        jobs = expected(len(rows), rows, p)
        i, j = demand(rows, inner)
        h = max(h, i+len(jobs))
        d = max(d, j+sum(len(xs) for _, _, xs in jobs))
    return h, d


def signed(rows, p, jobs, stats):
    n = len(rows)
    weights = [[(i+2*j) % 5 - 2 for i in range(n)] for j in range(p+2)]

    def pins(assignments):
        table = [[0]*n for _ in weights]
        total = 0
        for assignment in assignments:
            value = prod(w[v] for w, v in zip(weights, assignment))
            total += value
            for row, v in zip(table, assignment):
                row[v] += value
        return table, total

    actual, _ = pins((x, y)+tail for x, y, xs in jobs for tail in permutations(xs, p))
    direct, total = pins(a for a in permutations(range(n), p+2)
                         if all(z in rows[a[0]] and a[1] in rows[z] for z in a[2:]))
    assert actual == direct and all(sum(row) == total for row in actual)
    stats.update(entries=n*(p+2), sums=p+2, nonzero=sum(v != 0 for row in actual for v in row))


class Pool:
    def __init__(self, n, top, caps):
        self.g = n.bit_length()
        self.top = top
        self.heads = [(i % n) << (4*self.g) for i in range(caps[0])]
        self.data = [(i+1) % n for i in range(caps[1])]
        self.writes = 0

    def pack(self, s):
        e, u = s.measure()
        g = self.g
        h, d = self.top
        stop, ch = bump(2*g, h, e, len(self.heads))
        end, cd = bump(3*g, d, u, len(self.data))
        if stop is None or end is None:
            assert s.scans == 1 and not s.reads
            return False
        # Save, publish and restore a pair of tops. Replace the old capacity checks.
        delta = ch+cd + 3*(2*g+3*g) - (2*g+3*g)
        bill = charges(s, e, u)
        assert delta == 20*g+2
        assert (bill["loan"]+delta < bill["fresh"]) == (delta < g+5+e*(7*g+1)+u*(4*g+1))
        if e >= 3:
            assert bill["loan"]+delta < bill["fresh"]
        if not e:
            assert bill["loan"]+delta == 37*g+5
        self.top = stop, end
        for x, y, length, link in (s.retained() if e else ()):
            if length:
                tag, pos, used = link
                for _ in range(length):
                    assert pos < used and d < end
                    mark, image, pos = s.nodes[pos]
                    assert mark is tag
                    self.data[d] = image
                    d = advance(3*g, d, 1)
                    s.reads += 1
                assert pos == 0
            assert h < stop
            self.heads[h] = ((x << g | y) << (3*g)) | d
            h = advance(2*g, h, 1)
        assert (h, d) == self.top and s.reads == u and s.scans == 1+int(e > 0)
        self.writes += e+u
        return True

    def read(self, base):
        h, lo = base
        stop, end = self.top
        jobs = []
        while h < stop:
            key, hi = divmod(self.heads[h], 1 << (3*self.g))
            assert lo <= hi <= end
            x, y = divmod(key, 1 << self.g)
            jobs.append((x, y, [self.data[i] for i in reversed(range(lo, hi))]))
            lo = hi
            h = advance(2*self.g, h, 1)
        assert lo == end
        return jobs

    def run(self, rows, plan, stats, pins=False):
        for p, inner in plan:
            base = h, d = self.top
            old = self.heads[:], self.data[:]
            if not self.pack(Sweep(len(rows), rows if p else None, p)):
                assert self.top == base and (self.heads, self.data) == old
                return False
            stop, end = self.top
            assert self.heads[stop:] == old[0][stop:] and self.data[end:] == old[1][end:]
            success = self.run(rows, inner, stats, pins)
            assert self.top == (stop, end)
            if success:
                jobs = self.read(base)
                assert jobs == expected(len(rows), rows, p)
                stats.update(readbacks=1, resumed=int(bool(inner)), offset=int(h+d > 0))
                if pins:
                    signed(rows, p, jobs, stats)
            self.top = base
            assert self.heads[:h] == old[0][:h] and self.data[:d] == old[1][:d]
            if not success:
                stats.update(unwound=1)
                return False
        return True


def check_plan(rows, plan, stats):
    n = len(rows)
    g = n.bit_length()
    h, d = demand(rows, plan)
    mh, md = (1 << (2*g))-1, (1 << (3*g))-1
    for i, j in sorted({(0, 0), (min(2, mh), min(3, md)), (mh, 0), (0, md)}):
        exact = min(i+h, mh), min(j+d, md)
        caps = {exact, (mh, md)}
        if h and i+h <= mh:
            caps.add((i+h-1, exact[1]))
        if d and j+d <= md:
            caps.add((exact[0], j+d-1))
        for x, y in sorted(caps):
            pool = Pool(n, (i, j), (x, y))
            ok = pool.run(rows, plan, stats)
            assert ok == (i+h <= x and j+d <= y)
            assert pool.top == (i, j) and (len(pool.heads), len(pool.data)) == (x, y)
            stats.update(trials=1, accepted=int(ok), rejected=int(not ok),
                         late=int(not ok and pool.writes > 0),
                         overflow=int(i+h > mh or j+d > md))


def main():
    check_words()
    stats = Counter()
    for rows in ([], [[]], [[1, 1], [2], []], [[1, 2, 1], [3], [3], []],
                 [[j for j in range(5) if i != j]*2 for i in range(5)]):
        for p, q in product(range(4), repeat=2):
            leaf = (q, ())
            check_plan(rows, ((p, ()), leaf), stats)
            check_plan(rows, ((p, (leaf,)),), stats)
            check_plan(rows, ((p, (leaf, (0, (leaf,)))), leaf), stats)
    print("plans", dict(stats))
    assert stats["late"] and stats["unwound"] and stats["overflow"] and stats["resumed"]
    rows = [[1, 2, 3, 1], [4], [4], [4], []]
    seq = ((0, ()), (2, ()))
    nested = ((0, ((2, ()),)),)
    assert demand(rows, seq) == (20, 3) and demand(rows, nested) == (21, 3)
    print("five vertices, sequential and nested", demand(rows, seq), demand(rows, nested))
    stats = Counter()
    for rows in (rows, [[j for j in range(5) if i != j]*2 for i in range(5)]):
        pool = Pool(5, (2, 3), (63, 511))
        for p in range(4):
            assert pool.run(rows, ((p, ((1, ()), (2, ()))), (0, ())), stats, pins=True)
    print("signed", dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
