"""Bounded comparisons for growing packed headers and images.

The writer consumes linked chains. Fresh per-source buckets specify
the expected output of the forward header and reverse range readers.
"""
from collections import Counter
from itertools import permutations
from math import prod

from check_scratch import cases, directory, survey


class Block:
    def __init__(self, address, payload):
        self.address, self.payload = address, payload
        self.port = address + payload + 1
        self.data = []
        self.used = self.requests = self.copies = self.fills = self.peak = self.fee = 0

    def append(self, word):
        """Return the maximum bits held by this block during this append."""
        assert 0 <= word < 1 << self.payload
        c = overlap = len(self.data)
        self.fee += self.address + 1
        if self.used == c:
            size = c + c + 1
            assert size < 1 << self.address
            fresh = [word] * size
            overlap += size
            self.requests += 1
            self.fills += size
            self.fee += self.address + 1 + size*self.port
            for i in reversed(range(c)):
                fresh[i] = self.data[i]
                self.copies += 1
                self.fee += self.address + 1 + 2*self.port
            self.fee += self.address + 2  # failed decrement, branch and retirement
            self.data = fresh
        self.data[self.used] = word
        self.used += 1
        self.peak = max(self.peak, overlap)
        self.check()
        return overlap * self.payload

    def check(self):
        d, c, j = self.used, len(self.data), self.requests
        width, port = self.address, self.port
        assert d <= c <= 2*d and c < 1 << width
        assert c + 1 == 1 << j and j == d.bit_length()
        assert self.copies == c-j and self.fills == 2*c-j
        assert self.peak == c+c//2 <= 3*d
        assert self.fee == (d*(width+1) + j*(2*width+3)
                            + self.copies*(2*port+width+1) + self.fills*port)
        assert self.fee + (3*port-width-2)*j == (width+1)*d + (4*port+width+1)*c
        assert self.fee <= (8*port+3*width+3)*d

    def read(self, i):
        assert 0 <= i < self.used
        return self.data[i]


def expected(n, rows, p):
    if p == 0:
        return [(x, y, []) for x, y in permutations(range(n), 2)]
    outgoing = [list(dict.fromkeys(row)) for row in rows]
    jobs = []
    for x, row in enumerate(outgoing):
        buckets = {}
        for a in row:
            for y in outgoing[a]:
                if x != a and a != y:
                    buckets.setdefault(y, []).append(a)
        for y in reversed(buckets):
            if x != y and len(buckets[y]) >= p:
                jobs.append((x, y, buckets[y]))
    return jobs


def follow(nodes, used, length, pos):
    for _ in range(length):
        assert pos < used
        image, pos = nodes[pos]
        yield image


def chains(n, rows, p):
    if p == 0:
        for x in range(n):
            for y in range(n):
                if x != y:
                    yield x, y, ()
        return
    spans, keys, d = directory(rows)
    cap, live, _ = survey(spans, keys, d)
    nodes, touched, heads = [None]*cap, [None]*live, [(0, 0)]*n
    for x in range(n):
        used = seen = 0
        for i in range(*spans[x]):
            a = keys[i]
            for j in range(*spans[a]):
                y = keys[j]
                if a == x or a == y:
                    continue
                count, pos = heads[y]
                if count == 0:
                    touched[seen] = y
                    seen += 1
                nodes[used] = (a, pos)
                heads[y] = count+1, used
                used += 1
        for i in reversed(range(seen)):
            y = touched[i]
            count, pos = heads[y]
            if x != y and count >= p:
                yield x, y, follow(nodes, used, count, pos)
            heads[y] = (0, 0)


def compare(n, rows, p):
    g = n.bit_length()
    heads, images = Block(2*g, 5*g), Block(3*g, g)
    peak = longest = 0
    for x, y, chain in chains(n, rows, p):
        need = 1
        for image in chain:
            peak = max(peak, images.append(image) + 5*g*len(heads.data))
            need += 1
            assert need < 1 << (n+1).bit_length()
        longest = max(longest, need)
        word = ((x << g | y) << (3*g)) | images.used
        peak = max(peak, heads.append(word) + g*len(images.data))
    heads.check()
    images.check()
    e, u = heads.used, images.used
    if p:
        walks = sum(len(set(rows[a])) for row in rows for a in set(row))
        assert p*e <= u <= walks
    else:
        assert e == n*(n-1) and u == 0

    # The end of a bucket travels in its header. Only the live header
    # cursor controls the scan, including when there are no jobs.
    jobs = []
    lo = 0
    for i in range(e):
        pair, hi = divmod(heads.read(i), 1 << (3*g))
        x, y = divmod(pair, 1 << g)
        assert lo <= hi <= u
        jobs.append((x, y, [images.read(k) for k in reversed(range(lo, hi))]))
        lo = hi
    assert lo == u and jobs == expected(n, rows, p)

    assert longest == max((1+len(xs) for _, _, xs in jobs), default=0)
    h, a = len(heads.data), len(images.data)
    live, retained = g*(5*e + u), g*(5*h + a)
    envelope = g*max(5*heads.peak + a, 5*h + images.peak)
    assert live <= retained <= 2*live
    assert retained <= peak <= envelope <= 3*live
    fee = heads.fee + images.fee
    bound = (62*g+11)*e + (41*g+11)*u
    assert fee + (19*g+1)*heads.requests + (9*g+1)*images.requests == (
        (2*g+1)*e + (30*g+5)*h + (3*g+1)*u + (19*g+5)*a)
    assert fee <= bound
    return jobs, Counter(cases=1, headers=e, images=u, head_slots=h, image_slots=a,
        head_requests=heads.requests, image_requests=images.requests,
        copies=heads.copies+images.copies, fills=heads.fills+images.fills,
        live=live, retained=retained, peak=peak, envelope=envelope, fee=fee, bound=bound)


def signed():
    entries = sums = nonzero = 0
    for rows in ([[1, 1], [2], []], [[2, 1, 2], [3], [3, 3], []],
                 [[j for j in range(5) if j != i]*2 for i in range(5)]):
        n = len(rows)
        for p in range(4):
            jobs, _ = compare(n, rows if p else None, p)
            weights = [[(i+2*j) % 5 - 2 for j in range(n)] for i in range(p+2)]
            actual = [[0]*n for _ in weights]
            for x, y, images in jobs:
                for middle in permutations(images, p):
                    assignment = (x, y) + middle
                    term = prod(w[v] for w, v in zip(weights, assignment))
                    for line, v in zip(actual, assignment):
                        line[v] += term
            pins = [[0]*n for _ in weights]
            total = 0
            for a in permutations(range(n), p+2):
                if all(z in rows[a[0]] and a[1] in rows[z] for z in a[2:]):
                    term = prod(weights[i][v] for i, v in enumerate(a))
                    total += term
                    for i, v in enumerate(a):
                        pins[i][v] += term
            assert actual == pins and all(sum(line) == total for line in actual)
            entries += n*len(weights)
            nonzero += sum(value != 0 for line in actual for value in line)
            sums += len(weights)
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
