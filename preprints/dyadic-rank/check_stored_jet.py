"""Bounded check of the stored collision sieve. Run with python3 -B.

Compile ordered sibling rectangles to one shared arithmetic program.
The path strips group identical binary columns, so these test factors
work in every characteristic. This does not test rank discovery or
the sizes of the Lean stores. Literal injections supply the reference.
"""
from collections import Counter, defaultdict
from functools import reduce
from itertools import permutations, product
from math import factorial, prod
from random import Random


def literal(raw, rows, stats):
    n = len(raw)
    total = 0
    pins = [0] * (n * len(rows))
    seen = set()
    for images in permutations(range(n), len(rows)):
        x, y, *middle = images
        if all(z in raw[x] and y in raw[z] for z in middle):
            value = prod(row[a] for row, a in zip(rows, images, strict=True))
            total += value
            stats["injections"] += 1
            for i, a in enumerate(images):
                pins[n*i+a] += value
                if value:
                    seen.add(n*i+a)
    assert all(sum(pins[n*i:n*(i+1)]) == total for i in range(len(rows)))
    stats.update(pins=len(pins), negative=sum(v < 0 for v in pins),
                 cancelled=sum(pins[i] == 0 for i in seen),
                 zero_weights=sum(row.count(0) for row in rows))
    return total, pins


def cuts(order):
    """Each distinct ordered pair belongs to one oriented rectangle."""
    if len(order) >= 2:
        m = len(order)//2
        left, right = order[:m], order[m:]
        yield from cuts(left)
        yield from cuts(right)
        yield left, right
        yield right, left


def factors(raw, order, stats):
    """A pattern T contributes [x in T] times a linear form at y."""
    for left, right in cuts(order):
        groups = defaultdict(lambda: defaultdict(list))
        live = 0
        for z, row in enumerate(raw):
            pattern = tuple(x for x in left if z in raw[x])
            targets = [y for y in right if y in row]
            if pattern and targets:
                live += 1
                for y in targets:
                    groups[pattern][y].append(z)
        stats.update(rectangles=1, compressed=live > len(groups),
                     multi_column=len(groups) > 1)
        yield left, right, tuple(groups.items())


class Tape:
    """A register per input, literal or distinct binary operation."""
    def __init__(self, n, k):
        self.rows = [tuple(range(n*i, n*(i+1))) for i in range(k)]
        self.zero, self.minus = n*k, n*k+1
        self.ops = []
        self.ids = {}
        self.reused = 0

    def gate(self, mul, a, b):
        key = mul, a, b
        if key in self.ids:
            self.reused += 1
            return self.ids[key]
        j = self.minus + 1 + len(self.ops)
        self.ids[key] = j
        self.ops.append(key)
        return j

    def add(self, a, b):
        return self.gate(False, a, b)

    def mul(self, a, b):
        return self.gate(True, a, b)

    def sum(self, terms):
        return reduce(self.add, terms, self.zero)

    def check(self, out, inputs, total, pins, q):
        """One reverse pass, then a separate forward dual test per pin."""
        def ring(v):
            return v % q if q else v

        x = [ring(v) for v in inputs] + [0, ring(-1)]
        for mul, a, b in self.ops:
            x.append(ring(x[a]*x[b] if mul else x[a]+x[b]))
        assert x[out] == ring(total)
        u = [0]*len(x)
        u[out] = 1
        for j in reversed(range(self.minus+1, len(x))):
            mul, a, b = self.ops[j-self.minus-1]
            u[a] = ring(u[a] + (x[b]*u[j] if mul else u[j]))
            u[b] = ring(u[b] + (x[a]*u[j] if mul else u[j]))
        for i, value in enumerate(pins):
            d = [0]*(self.minus+1)
            d[i] = x[i]
            for mul, a, b in self.ops:
                d.append(ring(x[a]*d[b]+d[a]*x[b] if mul else d[a]+d[b]))
            assert d[out] == ring(value) == ring(x[i]*u[i])


def compile_sieve(n, p, blocks, stats):
    """Weights enter only when the completed program is evaluated."""
    t = Tape(n, p+2)
    source, target = t.rows[:2]
    width = max([1]+[len(groups) for _, _, groups in blocks])

    def rectangle(left, right, groups, paths):
        # row[j][y] holds the y factor of column j for one weighted path.
        cols = [[{y: t.sum(w[z] for z in indices[y]) for y in right}
                 for _, indices in groups] for w in paths]
        if len(left)+len(right) < width**(len(paths)//2):
            stats["direct"] += 1
            return t.sum(reduce(t.mul,
                                (t.sum(row[j][y] for j, (s, _) in enumerate(groups)
                                       if x in s) for row in cols),
                                t.mul(source[x], target[y])) for x in left for y in right)
        # Pair the two shore moments for each tuple of strip indices.
        stats["moment"] += 1
        terms = []
        for ids in product(range(len(groups)), repeat=len(paths)):
            a = t.sum(source[x] for x in left if all(x in groups[j][0] for j in ids))
            b = t.sum(reduce(t.mul, (cols[i][j][y] for i, j in enumerate(ids)),
                             target[y]) for y in right)
            terms.append(t.mul(a, b))
        return t.sum(terms)

    leaves = 0

    def eliminate(rows, paths):
        nonlocal leaves
        if not rows:
            leaves += 1
            return t.sum(rectangle(*block, paths) for block in blocks)
        head, *tail = rows
        free = eliminate(tail, paths+[head])
        collisions = []
        for i, row in enumerate(tail):
            merged = tuple(t.mul(a, b) for a, b in zip(head, row, strict=True))
            collisions.append(eliminate(tail[:i]+[merged]+tail[i+1:], paths))
        return t.add(free, t.mul(t.minus, t.sum(collisions)))

    out = eliminate(t.rows[2:], [])
    assert leaves == factorial(p)
    stats.update(programs=1, leaves=leaves, gates=len(t.ops), reused=t.reused)
    return t, out


def hosts(rng):
    for n in range(4):
        arcs = list(permutations(range(n), 2))
        for mask in range(2**len(arcs)):
            yield [[y for i, (x, y) in enumerate(arcs) if x == a and mask >> i & 1]
                   for a in range(n)]
    for n in range(4, 9):
        yield [[y for y in range(n) if y != x] for x in range(n)]
        for _ in range(12):
            yield [[y for y in range(n) if y != x and rng.randrange(3)] for x in range(n)]


def main():
    rng = Random(18292)
    stats = Counter()
    rings = (0, 2, 3, 17)
    for raw in hosts(rng):
        n = len(raw)
        for row in raw:
            row.extend(rng.choices(row, k=len(row)))
            rng.shuffle(row)
        stats.update(hosts=1, repeated=any(len(set(row)) < len(row) for row in raw))
        order = rng.sample(range(n), n)
        blocks = list(factors(raw, order, stats))
        for p in range(5 if n in (5, 6) else 4):
            t, out = compile_sieve(n, p, blocks, stats)
            signed = [[rng.randrange(-2, 3) for _ in order] for _ in range(p+2)]
            alternating = [[1]*n, [(-1)**x for x in range(n)]] + [[1]*n]*p
            for rows in (signed, alternating):
                total, pins = literal(raw, rows, stats)
                inputs = [v for row in rows for v in row]
                for q in rings:
                    t.check(out, inputs, total, pins, q)
                    stats.update(sweeps=1, marked=len(pins))
    assert all(stats[k] for k in ("negative", "cancelled", "repeated", "zero_weights",
                                  "multi_column", "compressed", "direct", "moment", "reused"))
    print("Stored jets over integers and modulo 2, 3, 17:", dict(stats))


if __name__ == "__main__":
    main()
