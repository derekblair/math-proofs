"""Bounded checks for counting retained lengths and replaying into dirty banks."""
from collections import Counter
from itertools import permutations
from math import prod

from check_destination import expected
from check_scratch import cases, directory, survey


def advance(width, pos, amount):
    carry, new = divmod(pos + amount, 1 << width)
    assert carry == 0
    return new


def fits(width, capacity, count):
    # Carry of capacity + complement(count) + 1.
    mask = (1 << width) - 1
    assert 0 <= capacity <= mask and 0 <= count <= mask
    return (capacity + (mask ^ count) + 1) >> width


class Sweep:
    def __init__(self, n, rows, p):
        self.n, self.p, self.g = n, p, n.bit_length()
        self.arcs = self.reads = self.scans = 0
        if p:
            self.spans, self.keys, self.arcs = directory(rows)
            b, t, _ = survey(self.spans, self.keys, self.arcs)
            self.nodes, self.live, self.heads = [None]*b, [None]*t, [(0, 0)]*n

    def retained(self):
        self.scans += 1
        self.walks = self.pushes = self.touches = 0
        if not self.p:
            for x, y in permutations(range(self.n), 2):
                yield x, y, 0, 0
            return
        # Tag each write to detect stale links even across successive passes.
        for x, span in enumerate(self.spans):
            tag = object()
            used = seen = 0
            for i in range(*span):
                a = self.keys[i]
                for j in range(*self.spans[a]):
                    y = self.keys[j]
                    self.walks += 1
                    if a == x or a == y:
                        continue
                    count, pos = self.heads[y]
                    if count == 0:
                        self.live[seen] = tag, y
                        seen += 1
                    self.nodes[used] = tag, a, pos
                    self.heads[y] = advance(self.g, count, 1), used
                    used += 1
            self.pushes += used
            self.touches += seen
            for j in reversed(range(seen)):
                mark, y = self.live[j]
                assert mark is tag
                count, pos = self.heads[y]
                if x != y and count >= self.p:
                    yield x, y, count, (tag, pos, used)
                self.heads[y] = 0, 0
            assert all(head == (0, 0) for head in self.heads)

    def measure(self):
        e = u = 0
        for _, _, length, _ in self.retained():
            e = advance(2*self.g, e, 1)
            u = advance(3*self.g, u, length)
        assert self.reads == 0
        self.need = e, u
        return self.need

    def replay(self, heads, images):
        e, u = self.need
        g = self.g
        if not (fits(2*g, len(heads), e) and fits(3*g, len(images), u)):
            return None
        if not e:
            assert not u
            return 0, 0, 0
        h = i = peak = 0
        for x, y, count, link in self.retained():
            need = advance((self.n+1).bit_length(), count, 1)
            if count:
                tag, pos, used = link
                for _ in range(count):
                    assert pos < used
                    mark, image, pos = self.nodes[pos]
                    self.reads += 1
                    assert mark is tag
                    images[i] = image
                    i = advance(3*g, i, 1)
                assert pos == 0
            heads[h] = ((x << g | y) << (3*g)) | i
            h = advance(2*g, h, 1)
            peak = max(peak, need)
        return h, i, peak


def charges(s, e, u):
    n, g, p = s.n, s.g, s.p
    d, w, c, t = s.arcs, s.walks, s.pushes, s.touches
    vertex = g + 1 + n*(2*g + 1)
    if p:
        assert p*e <= u <= w and t <= c <= w
        threshold = max(g, p.bit_length())
        head, node, stamp = 4*g+1, 5*g+1, 2*g+1
        push = 2*head + node + 4*g+1
        end = stamp + g + 2*head + g + threshold + 2
        scan = (n+d)*(5*g+1 + 2*g+1) + (d+w)*(4*g+1 + 3*g+1)
        extra = (1 + vertex + n*(1 + g+1 + 3*g) + scan + w*(2*g+4)
                 + c*push + t*(end + stamp + g+1))
        assert extra == (1 + vertex + n*(4*g+2) + (n+2*d+w)*(7*g+2)
                         + w*(2*g+4) + c*(17*g+4) + t*(15*g+threshold+7))
    else:
        assert e == n*(n-1) and u == 0
        extra = 1 + vertex + n*(1 + vertex + n*(g+1))
    width = (n+1).bit_length()
    fee = 17*g+3 + (5*g+width)*e + (extra if e else 0)
    credit = width*u
    provision = g+5 + e*(7*g+1) + u*(4*g+1)
    if not e:
        assert fee + provision == 18*g+8
    else:
        # Replace one peak addition per image by one per header.
        assert fee-credit == 17*g+3 + 5*g*e + extra + (e-u)*width
    h, a = (1 << e.bit_length()) - 1, (1 << u.bit_length()) - 1
    growth = ((2*g+1)*e + (30*g+5)*h - (19*g+1)*e.bit_length()
              + (3*g+1)*u + (19*g+5)*a - (9*g+1)*u.bit_length())
    return Counter(loan=fee-credit, growth=growth, fresh=fee+provision-credit, credit=credit,
                   loan_cheaper=int(fee < growth+credit), fresh_cheaper=int(fee+provision < growth+credit),
                   loan_equal=int(fee == growth+credit), fresh_equal=int(fee+provision == growth+credit),
                   skipped=int(not e), exact_bits=g*(5*e+u), padded_bits=g*(5*h+a))


def compare(n, rows, p):
    s = Sweep(n, rows, p)
    e, u = s.measure()
    g = s.g
    jobs = expected(n, rows, p)
    stats = charges(s, e, u)
    stats.update(cases=1, headers=e, images=u, rejected=0, accepted=0)
    sizes = [(e, u), (min(e+3, (1 << (2*g))-1), min(u+4, (1 << (3*g))-1))]
    if e:
        sizes.append((e-1, u))
    if u:
        sizes.append((e, u-1))
    for h, a in dict.fromkeys(sizes):
        # Even the spare words decode as legal cells.
        heads = [((i % n) << (4*g)) | u for i in range(h)]
        images = [(i+1) % n for i in range(a)]
        before = heads[:], images[:], s.reads, s.scans
        result = s.replay(heads, images)
        if h < e or a < u:
            assert result is None and (heads, images, s.reads, s.scans) == before
            stats["rejected"] += 1
            continue
        assert result == (e, u, max((len(xs)+1 for _, _, xs in jobs), default=0))
        assert heads[e:] == before[0][e:] and images[u:] == before[1][u:]
        assert s.reads - before[2] == u and s.scans - before[3] == int(e > 0)
        stats["accepted"] += 1
        decoded, lo = [], 0
        for word in heads[:e]:
            pair, hi = divmod(word, 1 << (3*g))
            x, y = divmod(pair, 1 << g)
            assert lo <= hi <= u
            decoded.append((x, y, images[lo:hi][::-1]))
            lo = hi
        assert lo == u and decoded == jobs
    return decoded, stats


def signed():
    entries = sums = nonzero = 0
    for rows in ([[1, 1], [2], []], [[2, 1, 2], [3], [3, 3], []],
                 [[j for j in range(5) if j != i]*2 for i in range(5)]):
        n = len(rows)
        for p in range(4):
            jobs, _ = compare(n, rows if p else None, p)
            weights = [[(i+2*j) % 5 - 2 for j in range(n)] for i in range(p+2)]

            def pins(assignments):
                table = [[0]*n for _ in weights]
                total = 0
                for assignment in assignments:
                    value = prod(w[v] for w, v in zip(weights, assignment))
                    total += value
                    for row, v in zip(table, assignment):
                        row[v] += value
                return table, total

            actual, _ = pins((x, y)+middle for x, y, xs in jobs for middle in permutations(xs, p))
            direct, total = pins(a for a in permutations(range(n), p+2)
                                 if all(z in rows[a[0]] and a[1] in rows[z] for z in a[2:]))
            assert actual == direct and all(sum(row) == total for row in actual)
            entries += n*len(weights)
            sums += len(weights)
            nonzero += sum(v != 0 for row in actual for v in row)
    print("signed entries, nonzero, row sums", entries, nonzero, sums)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    totals = Counter()
    for n in range(16):
        totals.update(compare(n, None, 0)[1])
    print("arity 0", dict(totals))
    for p in (1, 2, 64):
        totals = Counter()
        for rows in cases():
            _, stats = compare(len(rows), rows, p)
            totals.update(stats)
            if p == 1 and len(rows) == 15:
                print("order 15", dict(stats))
        print("arity", p, dict(totals))
    signed()
