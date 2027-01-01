"""Replay one Boolean DAG per supplied tree on every pair of edge masks."""
from array import array
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, islice, product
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
        self.blocks = []
        self.registers = {}

    def pin(self, cell):
        flag, pair = cell
        if flag in self.registers:
            return len(self.blocks) - 1 - self.registers[flag]
        assert flag < 2+self.inputs and all(i < 2+self.inputs for bus in pair for i in bus)
        return cell

    def block(self, op, args, out):
        refs = tuple(self.pin(arg) for arg in args)
        assert out[0] not in self.registers
        self.registers[out[0]] = len(self.blocks)
        self.blocks.append((op, refs, out))
        return out

    def multiply_cells(self, x, y):
        return self.block("mul", (x, y), (self.both(x[0], y[0]), self.times(x[1], y[1])))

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
        return self.block("alt", (x, y), out)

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
        raw, table, skips = [], {}, 0
        if node.edge:
            start = ports[node.edge]
            take = start+1
            weight = range(start+2, start+2+s)
        if not children:
            raw.append((((radix.slots.OFF,)*width, ()), (1, (zero, gate.wires(k, 1)))))
        else:
            for keys in product(*children):
                vals = [t[key] for t, key in zip(children, keys, strict=True)]
                for out, _, degree, sign in radix.slots.choices(
                        i, program, maps, keys, dummy, set(), set(), scratch):
                    assert degree == 0 or (degree == 1 and node.edge is not None)
                    pair = weight if degree else zero, gate.wires(k, sign << ((m+1)*degree))
                    cell = (take if degree else 1, pair)
                    if node.edge and not degree:
                        cell = g.block("skip", ((start, pair),), (g.xor(start, 1), pair))
                        skips += 1
                    for child in reversed(vals):
                        cell = g.multiply_cells(child, cell)
                    raw.append((out, cell))
        for key, item in reversed(raw):
            table[key] = g.compete(item, table[key]) if key in table else item
        products = len(children)*len(raw)
        competitions = len(raw)-len(table)
        assert g.count-before == (products*(10*s+11*k*k+1) + competitions*(21*s+13*k+1)
                                  + skips)
        stats["skips"] += skips
        stats["products"] += products
        stats["competitions"] += competitions
        if len(children) == 2:
            stats["join emissions"] += len(raw)
        tables.append(table)
    stats["networks"] += 1
    stats["gates"] += g.count
    stats["instructions"] += len(g.blocks)
    assert len(g.blocks) <= g.count
    return g, tables


def serial(graph, root, read, s, k, stats, inspect):
    """Compute with integers, scanning the stack for each register operand."""
    stack, visits = [], 0
    mask = (1 << k)-1

    def data(cell):
        flag, (w, r) = cell
        return read([flag]), read(w), read(r)

    def fetch(pin):
        nonlocal visits
        if not isinstance(pin, int):
            return data(pin)
        assert 0 <= pin < len(stack)
        visits += pin+1
        return next(islice(reversed(stack), pin, None))

    for op, refs, expected in graph.blocks:
        x = a, w, r = fetch(refs[0])
        if op == "skip":
            out = 1-a, w, r
        else:
            y = b, v, q = fetch(refs[1])
            if op == "mul":
                out = a & b, (w+v+(1 << (s-1))) % (1 << s), (r*q) & mask
            elif not b or (a and w > v):
                out = x
            elif not a or v > w:
                out = y
            else:
                out = 1, w, (r+q) & mask
        if inspect:
            assert out == data(expected)
            stats["block checks"] += 1
        stack.append(out)
    assert fetch(graph.pin(root)) == data(root)
    assert visits <= len(stack)**2
    stats["cell visits"] += visits


def indices(edges, families, results, stats):
    """Use just the cached circuit answers to navigate every nonempty fiber."""
    for (weights, req, ban), result in results.items():
        if result is None:
            continue
        best, fields = result
        opts = [s for s in families if req <= s and not s & ban
                and sum(w for e, w in zip(edges, weights, strict=True) if e in s) == best]
        for size in [None, *(i for i, count in enumerate(fields) if count)]:
            ordered = sorted((s for s in opts if size is None or len(s) == size),
                             key=lambda s: tuple(e in s for e in edges))
            for rank, target in enumerate(ordered):
                yes, no, offset, inverse = req, ban, rank, 0
                for e in edges + edges[:1]:
                    sub = results[weights, yes, no | {e}]
                    count = 0
                    if sub:
                        assert sub[0] <= best
                        stats["lower optima"] += sub[0] < best
                        if sub[0] == best:
                            count = sum(sub[1]) if size is None else sub[1][size]
                    assert (offset >= count) == (e in target)
                    if offset < count:
                        no = no | {e}
                    else:
                        yes = yes | {e}
                        offset -= count
                        inverse += count
                assert offset == 0 and yes == target and inverse == rank
                stats["round trips"] += 1


def check(edges, bags, stats):
    n = max((v for bag in bags for v in bag), default=-1) + 1
    program = radix.normalize(n, edges, bags, [None] + [0]*(len(bags)-1))
    width = max(1, max(len(x.bag) for x in program))
    maps = radix.fiber.schedule(program, width)
    d = len(edges)+1
    s = max(len(edges).bit_length(), 1) + 111 + 1
    bias = 1 << (s-1)
    graph, tables = compile_tree(program, maps, width, edges, s, stats)
    root, = tables[-1].values()
    results = {}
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

            serial(graph, root, read, s, d*d, stats, j == 0)
            key = tuple(weights[e] for e in edges), frozenset(req), frozenset(ban)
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
                results[key] = None
                stats["absent roots"] += 1
                continue
            best = max(feasible.values())
            sizes = Counter(len(x) for x, w in feasible.items() if w == best)
            (objective, residue), = live.values()
            assert objective == best
            fields = tuple((residue >> (i*d)) & ((1 << d)-1) for i in range(d))
            assert fields == tuple(sizes[i] for i in range(d))
            results[key] = best, fields
            stats["fields"] += d
            stats["histograms"] += 1
    indices(edges, families, results, stats)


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
                                  "absent rows", "conflicts", "absent roots", "fields",
                                  "cell visits", "block checks", "lower optima", "round trips"))
    print(stats)


if __name__ == "__main__":
    main()
