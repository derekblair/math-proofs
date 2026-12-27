"""Tiny finite checks of forward neighbor growth and untrimmed interval reads."""
from itertools import permutations
from math import prod


class Buffer:
    def __init__(self, n):
        self.g = n.bit_length()
        self.width = 2 * self.g
        self.port = self.width + self.g + 1
        self.limit = 1 << self.width
        self.fee = 0
        self.data = []
        self.used = self.requests = self.copies = self.fills = self.peak = 0

    def append(self, y):
        c = len(self.data)
        self.fee += self.width + 1  # comparison and branch
        if self.used == c:
            size = 2 * c + 1
            assert size < self.limit
            self.fee += self.width + 1  # adder and request
            fresh = [y] * size
            self.fee += size * self.port
            self.requests += 1
            self.fills += size
            self.peak = max(self.peak, c + size)
            for i in range(c - 1, -1, -1):
                fresh[i] = self.data[i]
                self.fee += self.width + 1 + 2 * self.port
                self.copies += 1
            self.fee += self.width + 1 + 1  # failed borrow, branch, retirement
            self.data = fresh
        assert self.used < len(self.data)
        self.data[self.used] = y
        self.used += 1

    def check_prefix(self):
        c, d, r = len(self.data), self.used, self.requests
        assert d <= c < self.limit and c <= 2 * d
        assert c + 1 == 1 << r
        assert self.copies + r == c
        assert self.fills + r == 2 * c
        assert self.peak == c + c // 2 <= 3 * d
        assert r == d.bit_length()
        assert max(r, self.copies) < self.limit
        assert max(self.peak, self.fills) < 2 * self.limit
        g = self.g
        assert self.fee + (7*g + 1)*r == (2*g + 1)*d + (14*g + 5)*c
        assert self.fee <= (30*g + 11)*d
        if c:
            assert 2 * self.peak + 1 == 3 * c


def load(n, rows, p):
    buf, spans = Buffer(n), []
    buf.check_prefix()
    if p == 0:
        return buf, spans
    stamps = [n] * n
    for x, row in enumerate(rows):
        start = buf.used
        for y in row:
            if stamps[y] != x:
                stamps[y] = x
                buf.append(y)
            buf.check_prefix()
        spans.append((start, buf.used))
    return buf, spans


def check(rows):
    n = len(rows)
    buf, spans = load(n, rows, 1)
    expected = [list(dict.fromkeys(row)) for row in rows]

    def read(x):
        start, stop = spans[x]
        assert 0 <= start <= stop <= buf.used
        for i in range(start, stop):
            yield buf.data[i]

    assert buf.used == sum(map(len, expected))
    assert [list(read(x)) for x in range(n)] == expected
    walks = [(x, y, z) for x in range(n) for y in read(x) for z in read(y)]
    assert walks == [(x, y, z) for x in range(n) for y in expected[x] for z in expected[y]]
    raw = sum(map(len, rows))
    width = max(map(len, rows), default=0).bit_length()
    spool = n*(width + 1) + raw*(2*(width + buf.g + 1) + 2*width + 1)
    return raw, buf.used, len(walks), buf.requests, buf.copies, buf.fills, buf.fee, spool


def cases():
    # Every directed graph including loops through three vertices.
    for n in range(4):
        for mask in range(1 << (n * n)):
            yield [[y for y in range(n) if mask >> (n * x + y) & 1] for x in range(n)]
    yield [[1, 2, 1, 2], [3, 3], [3], []]
    yield [[], [1] * 257, [], [1] * 17]
    # Reach an all-ones capacity word while retaining unused slots.
    for n in (3, 7, 15):
        row = list(reversed(range(n)))
        yield [row + row for _ in range(n)]


def signed():
    # Compare assignments generated from padded two-hop reads with
    # direct injective assignments tested against the raw rows.
    entries = sums = nonzero = 0
    for rows in ([[1, 1], [2], []], [[2, 1, 2], [3], [3, 3], []],
                 [[j for j in range(5) if j != i] * 2 for i in range(5)]):
        n = len(rows)
        for p in range(4):
            weights = [[(i + 2*j) % 5 - 2 for j in range(n)] for i in range(2+p)]
            buf, spans = load(n, rows, p)
            actual = [[0]*n for _ in weights]
            for x, y in permutations(range(n), 2):
                images = []
                if p:
                    for i in range(*spans[x]):
                        z = buf.data[i]
                        if z != x and z != y and any(
                                buf.data[j] == y for j in range(*spans[z])):
                            images.append(z)
                for middle in permutations(images, p):
                    assignment = (x, y) + middle
                    term = prod(w[a] for w, a in zip(weights, assignment))
                    for line, a in zip(actual, assignment):
                        line[a] += term
            expected = [[0]*n for _ in weights]
            total = 0
            for a in permutations(range(n), p+2):
                if all(z in rows[a[0]] and a[1] in rows[z] for z in a[2:]):
                    term = prod(weights[i][v] for i, v in enumerate(a))
                    total += term
                    for i, v in enumerate(a):
                        expected[i][v] += term
            assert actual == expected and all(sum(line) == total for line in actual)
            sums += len(weights)
            entries += n*len(weights)
            nonzero += sum(value != 0 for line in actual for value in line)
    print("signed entries, nonzero, row sums", entries, nonzero, sums)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    # None would fail even an attempt to iterate over the input.
    buf, spans = load(4, None, 0)
    assert not spans and not buf.data and buf.requests == 0
    results = [check(rows) for rows in cases()]
    print("positive cases", len(results), "zero-arity bypass", 1)
    print("raw, distinct, walks, requests, copies, fills, fee, spool", *map(sum, zip(*results)))
    print("fee below, equal, above spool",
          *(sum((fee > spool) - (fee < spool) == k for *_, fee, spool in results)
            for k in (-1, 0, 1)))
    print("last case", *results[-1])
    signed()


if __name__ == "__main__":
    main()
