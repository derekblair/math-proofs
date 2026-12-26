"""Compare the entire raw-row circuit to direct orbit minimization.

Each bit position of a Python integer is a separate raw input of the
same shape. A gate on two such integers runs once for every input.
Only the existing writer, byte comparison and basic gates are shared.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import permutations, product
from math import factorial
from pathlib import Path


spec = spec_from_file_location("keys", Path(__file__).with_name("urm-key-bits-audit.py"))
keys = module_from_spec(spec)
spec.loader.exec_module(keys)
gate = keys.gate


def rows(b, n, m):
    """Order by fields and numeric indices, before little-endian encoding."""
    flags = tuple(product(range(2), repeat=b))
    ends = tuple(product(range(b+n), repeat=2))
    for a, d, p, s, r in product(flags, flags, product(ends, repeat=m),
                                 product(range(2), repeat=m), product(range(b+m+1), repeat=b+m)):
        yield n, m, a, d, p, s, r


def minimum(b, row):
    """Remove redundant fields directly, without enumerating presentations."""
    n, m, a, d, p, s, r = row
    live = a + (1,)*m
    used = sorted({v for i, v in enumerate(r) if live[i]})
    rank = tuple(used.index(v) if live[i] else 0 for i, v in enumerate(r))

    def rename(f, g):
        def vertex(i):
            return i if i < b else b+f[i-b]

        pairs = tuple(tuple(sorted(map(vertex, p[j]))) for j in g)
        return (n, m, a, d, pairs, tuple(s[j] for j in g),
                rank[:b] + tuple(rank[b+j] for j in g))

    return min(rename(f, g) for f in permutations(range(n)) for g in permutations(range(m)))


class Circuit(gate.Gates):
    def __init__(self, b, n, m, count):
        super().__init__()
        self.b, self.n, self.m = b, n, m
        self.w = max(7*b+1, b+n+m+1).bit_length()
        self.ones = (1 << count)-1

    def constant(self, bits):
        return [self.ones*x for x in bits]

    def different(self, x, y):
        mismatch = 0
        for i, j in zip(x, y, strict=True):
            mismatch = self.either(mismatch, self.xor(i, j))
        return mismatch

    def read(self, bits):
        b, n, m = self.b, self.n, self.m
        it = iter(bits)

        def take(k):
            return [next(it) for _ in range(k)]

        a, d = take(b), take(b)
        pairs = [(take(self.w), take(self.w)) for _ in range(m)]
        flags = take(m)
        ranks = [take(self.w) for _ in range(b+m)]
        assert next(it, None) is None
        ends = []
        for x, y in pairs:
            col = []
            for v in range(b+n):
                z = self.constant(gate.wires(self.w, v))
                miss = self.both(self.different(x, z), self.different(y, z))
                col.append(self.xor(miss, self.ones))
            ends.append(col)
        live = a + [self.ones]*m
        order = []
        for i, x in enumerate(ranks):
            col = []
            for j, y in enumerate(ranks):
                _, carry = self.ripple(y, [self.xor(u, self.ones) for u in x], self.ones)
                col.append(self.both(live[i], self.both(live[j], carry)))
            order.append(col)
        return a, d, ends, flags, order

    def trial(self, source, target, f, g):
        a, d, ends, s, order = source
        vs = list(range(self.b)) + [self.b+i for i in f]
        ts = list(range(self.b)) + [self.b+j for j in g]
        groups = (a, d, [ends[j][v] for j in g for v in vs],
                  [s[j] for j in g], [order[i][j] for i in ts for j in ts])
        hits = [self.xor(self.different(x, y), self.ones)
                for x, y in zip(groups, target, strict=True)]
        out = hits[0]
        for hit in hits[1:]:
            out = self.both(out, hit)
        return out

    def run(self, bank):
        size = len(bank[0])
        inputs = [int(''.join(str(bit) for bit in col), 2) for col in zip(*bank, strict=True)]
        a, d, ends, s, order = self.read(inputs)
        target = a, d, sum(ends, []), s, sum(order, [])
        result = [0]*size
        seen = 0
        for row in reversed(bank):
            raw = self.constant(row)
            source = self.read(raw)
            hit = 0
            for f in permutations(range(self.n)):
                for g in permutations(range(self.m)):
                    hit = self.either(hit, self.trial(source, target, f, g))
            seen |= hit
            result = [self.xor(y, self.both(hit, self.xor(x, y)))
                      for x, y in zip(raw, result, strict=True)]
        assert seen == self.ones
        return [bytes((x >> i) & 1 for x in result) for i in reversed(range(len(bank)))]


def check(b, n, m, stats, samples):
    raw = list(rows(b, n, m))
    if not raw:
        stats["empty layers"] += 1
        return
    prefix = bytes([1]*n + [0] + [1]*m + [0])
    bank = [keys.encode(b, x)[len(prefix):] for x in raw]
    circuit = Circuit(b, n, m, len(bank))
    output = circuit.run(bank)
    w = circuit.w
    size = 2*b+m+(b+3*m)*w
    fields = 2*b+m*(b+n)+m+(b+m)**2
    read = m*(b+n)*(4*w+2)+(b+m)**2*(6*w+2)
    test = 2*fields+9
    names = factorial(n)*factorial(m)
    price = read + len(raw)*(read + names*(test+1) + 3*size)
    assert len(bank[0]) == size and circuit.count == price
    for x, y in zip(raw, output, strict=True):
        expected = minimum(b, x)
        assert prefix+y == keys.encode(b, expected)
        stats["changed"] += x != expected
        stats["inactive ranks cleared"] += any(not a and r for a, r in zip(x[2], x[-1][:b]))
        samples.setdefault(b, []).append((expected, prefix+y))
    stats["shapes"] += 1
    stats["rows"] += len(raw)
    stats["representatives"] += len(set(output))
    stats["trials"] += len(raw)**2 * names
    stats["gates"] += len(raw)*price


def collect(samples, stats):
    """Compare collision instruction operands and stored reference order."""
    for b, xs in samples.items():
        jobs = sorted(xs + xs[::5], key=lambda x: x[1][::-1])
        for start in range(0, len(jobs), 31):
            table, ref = [], {}
            trace, expected = [], []
            for i, (semantic, bits) in reversed(list(enumerate(jobs[start:start+31]))):
                if semantic in ref:
                    expected.append((i, ref[semantic]))
                    ref[semantic] = -len(expected)
                else:
                    ref[semantic] = i
                for j, (key, source) in enumerate(table):
                    hit, cost = keys.compare(bits, key)
                    stats["comparison gates"] += cost
                    stats["tests"] += 1
                    if hit:
                        trace.append((i, source))
                        table[j] = (key, -len(trace))
                        break
                else:
                    table.append((bits, i))
            assert trace == expected
            assert table == [(keys.encode(b, row), v) for row, v in ref.items()]
            stats["collisions"] += len(trace)
            stats["batches"] += 1


def main():
    stats, samples = Counter(), {}
    for shape in product(range(2), range(2), range(3)):
        check(*shape, stats, samples)
    for shape in [(0, 2, 2), (1, 2, 1), (2, 0, 1), (2, 0, 0)]:
        check(*shape, stats, samples)
    collect(samples, stats)
    assert stats["rows"] == 27386 and stats["representatives"] == 1356
    assert stats["trials"] == 608355442 and stats["collisions"] == 30501
    print(stats)


if __name__ == "__main__":
    main()
