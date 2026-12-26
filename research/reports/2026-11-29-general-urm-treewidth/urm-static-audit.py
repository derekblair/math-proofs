"""Replay one Boolean DAG per supplied tree on every pair of edge masks."""
from array import array
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path

spec = spec_from_file_location("score", Path(__file__).with_name("urm-score-audit.py"))
score = module_from_spec(spec)
spec.loader.exec_module(score)
radix, gate = score.radix, score.gate


class Network(score.Signed):
    """Numbers 0 and 1 name constants. Other input wires precede all gates."""

    def __init__(self, inputs):
        super().__init__()
        self.inputs = inputs
        self.ops = bytearray()
        self.left = array("I")
        self.right = array("I")
        self.comparisons = []

    def emit(self, op, x, y):
        out = 2 + self.inputs + self.count
        assert 0 <= x < out and 0 <= y < out
        self.ops.append(op)
        self.left.append(x)
        self.right.append(y)
        self.count += 1
        return out

    def xor(self, x, y):
        return self.emit(0, x, y)

    def both(self, x, y):
        return self.emit(1, x, y)

    def either(self, x, y):
        return self.emit(2, x, y)

    def select(self, flag, x, y):
        return tuple([self.xor(b, self.both(flag, self.xor(a, b)))
                      for a, b in zip(xs, ys, strict=True)] for xs, ys in zip(x, y, strict=True))

    def compete(self, x, y):
        top = self.best(x[1], y[1])
        first = self.select(x[0], top, y[1])
        out = self.either(x[0], y[0]), self.select(y[0], first, x[1])
        self.comparisons.append((x, y, out))
        return out

    def run(self, batch):
        """Bit j of each stored word belongs to query j of this batch."""
        assert 1 <= len(batch) <= 64
        values = array("Q", [0, (1 << len(batch)) - 1])
        for column in zip(*batch, strict=True):
            values.append(gate.value(column))
        assert len(values) == 2 + self.inputs
        for op, x, y in zip(self.ops, self.left, self.right, strict=True):
            a, b = values[x], values[y]
            values.append(a ^ b if op == 0 else a & b if op == 1 else a | b)
        return values


def compile_tree(program, maps, width, edges, s, stats):
    """Enumerate structural choices once. Each edge supplies required, allowed and score."""
    m, k = len(edges), (len(edges)+1)**2
    g = Network(m * (2+s))
    ports = {e: 2 + i*(2+s) for i, e in enumerate(edges)}
    zero = gate.wires(s, 1 << (s-1))
    dummy = dict.fromkeys(edges, 0)
    tables, scratch = [], Counter()
    for i, node in enumerate(program):
        before = g.count
        children = [tables[j] for j in node.children]
        raw, table = [], {}
        if node.edge:
            start = ports[node.edge]
            skip, take = g.xor(start, 1), start+1
            weight = range(start+2, start+2+s)
        else:
            skip, take, weight = 1, 0, zero
        if not children:
            raw.append((((radix.slots.OFF,)*width, ()), (1, (zero, gate.wires(k, 1)))))
        else:
            for keys in product(*children):
                vals = [t[key] for t, key in zip(children, keys, strict=True)]
                for out, _, degree, sign in radix.slots.choices(
                        i, program, maps, keys, dummy, set(), set(), scratch):
                    assert degree == 0 or (degree == 1 and node.edge is not None)
                    flag = take if degree else skip
                    pair = weight if degree else zero, gate.wires(k, sign << ((m+1)*degree))
                    for live, child in reversed(vals):
                        flag, pair = g.both(live, flag), g.times(child, pair)
                    raw.append((out, (flag, pair)))
        for key, item in reversed(raw):
            table[key] = g.compete(item, table[key]) if key in table else item
        products = len(children)*len(raw)
        competitions = len(raw)-len(table)
        assert g.count-before == (products*(10*s+11*k*k+1) + competitions*(21*s+13*k+1)
                                  + int(node.edge is not None))
        stats["products"] += products
        stats["competitions"] += competitions
        if len(children) == 2:
            stats["join emissions"] += len(raw)
        tables.append(table)
    stats["networks"] += 1
    stats["gates"] += g.count
    return g, tables


def check(edges, bags, stats):
    n = max((v for bag in bags for v in bag), default=-1) + 1
    program = radix.normalize(n, edges, bags, [None] + [0]*(len(bags)-1))
    width = max(1, max(len(x.bag) for x in program))
    maps = radix.fiber.schedule(program, width)
    d = len(edges)+1
    s = max(len(edges).bit_length(), 1) + 111 + 1
    bias = 1 << (s-1)
    graph, tables = compile_tree(program, maps, width, edges, s, stats)
    families = [x for x in radix.slots.core.matchings(edges)
                if radix.slots.core.unique_matching(edges, x)]
    signed = {e: (2**111, -2**111, 7, -9)[i % 4] for i, e in enumerate(edges)}
    queries = [(weights, {e for e, p in zip(edges, mask) if p & 1},
                {e for e, p in zip(edges, mask) if p & 2})
               for mask in product(range(4), repeat=len(edges))
               for weights in (dict.fromkeys(edges, 0), signed)]

    def inputs(weights, req, ban):
        return [bit for e in edges for bit in
                (int(e in req), int(e not in ban), *gate.wires(s, bias+weights[e]))]

    for first in range(0, len(queries), 64):
        batch = queries[first:first+64]
        bits = graph.run([inputs(*q) for q in batch])
        for j, (weights, req, ban) in enumerate(batch):
            def read(bus):
                return gate.value((bits[x] >> j) & 1 for x in bus)

            for (x, (a, u)), (y, (b, v)), (z, (w, r)) in graph.comparisons:
                left, right, out = ((bits[h] >> j) & 1 for h in (x, y, z))
                assert out == (left | right)
                if left and right:
                    p, q = read(a), read(b)
                    mass = read(u) + read(v) if p == q else read(u) if p > q else read(v)
                    assert read(w) == max(p, q) and read(r) == mass % (1 << (d*d))
                    stats["ties"] += p == q
                    stats["zero ties"] += p == q and read(r) == 0
                elif out:
                    assert (read(w), read(r)) == ((read(a), read(u)) if left else (read(b), read(v)))
                    stats["single live"] += 1
                else:
                    stats["neither live"] += 1

            sparse = radix.tables(program, maps, width, weights, req, ban, Counter())
            for table, expected in zip(tables, sparse, strict=True):
                live = {key: (read(w)-bias, read(r)) for key, (flag, (w, r)) in table.items()
                        if (bits[flag] >> j) & 1}
                assert live == expected
                stats["tables"] += 1
                stats["live"] += len(live)
                stats["absent rows"] += len(table)-len(live)
                stats["live zero"] += sum(r == 0 for _, r in live.values())
            stats["queries"] += 1
            stats["conflicts"] += bool(req & ban)
            feasible = {x: sum(weights[e] for e in x) for x in families if req <= x and not ban & x}
            if not feasible:
                assert not live
                stats["absent roots"] += 1
                continue
            best = max(feasible.values())
            sizes = Counter(len(x) for x, w in feasible.items() if w == best)
            (objective, residue), = live.values()
            assert objective == best
            for i in range(d):
                assert ((residue >> (i*d)) & ((1 << d)-1)) == sizes[i]
                stats["fields"] += 1
            stats["histograms"] += 1


def main():
    stats = Counter()
    check([], [()], stats)
    pairs = list(combinations(range(3), 2))
    for mask in range(1 << len(pairs)):
        check([e for i, e in enumerate(pairs) if mask >> i & 1], [range(3)], stats)
    check([(0, 1), (0, 2), (0, 3)], [range(4)], stats)
    check([(0, 1), (2, 3)], [(), (0, 1), (2, 3)], stats)
    check([(0, 2), (1, 2), (0, 3), (1, 3)], [(0, 1), (0, 1, 2), (0, 1, 3)], stats)
    assert all(stats[k] for k in ("competitions", "join emissions", "live zero",
                                  "single live", "neither live", "zero ties",
                                  "absent rows", "conflicts", "absent roots", "fields"))
    print(stats)


if __name__ == "__main__":
    main()
