"""Cross-check the right-fold assembler against the forward Boolean DAG.

The two compilers share the slot transition generator. They number instructions
independently, visit siblings in different orders and use opposite edge orders.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path
from typing import NamedTuple

spec = spec_from_file_location("routing", Path(__file__).with_name("urm-routing-audit.py"))
routing = module_from_spec(spec)
spec.loader.exec_module(routing)
static, radix, gate = routing.static, routing.radix, routing.gate


class Literal(NamedTuple):
    live: int
    residue: int
    edge: tuple[int, int] | None = None


class Writer:
    """An integer is the absolute number of an instruction already emitted."""

    def __init__(self, edges, s, stats):
        self.edges = tuple(edges)
        self.m, self.s, self.k = len(edges), s, (len(edges)+1)**2
        self.tape, self.events, self.stats = bytearray(), [], stats

    def pin(self, x):
        j = len(self.events)
        reg = None
        if isinstance(x, int):
            assert 0 <= x < j
            reg = j-1-x
            self.stats["nonlocal reads"] += reg > 0
            x = Literal(0, 0)
        self.tape.append(x.live)
        self.tape.extend(gate.wires(self.s, 1 << (self.s-1)))
        self.tape.extend(gate.wires(self.k, x.residue))
        self.tape.extend(e == x.edge for e in self.edges)
        self.tape.extend(i == reg for i in range(j))

    def write(self, node, row, stage, op, x, y):
        self.tape.extend((op == "skip", op == "alt"))
        self.pin(x)
        self.pin(y)
        # Event labels allow comparison with the forward DAG after scheduling.
        self.events.append((node, op == "alt", -row if op == "alt" else row, stage, op))
        return len(self.events)-1

    def compile(self, tree, maps, width):
        dummy = dict.fromkeys(self.edges, 0)
        initial = (radix.slots.OFF,)*width, ()
        tables = {}

        def visit(i):
            node = tree[i]
            children = [visit(j) for j in node.children]
            scratch, jobs = Counter(), []
            if not children:
                jobs.append((initial, (), 0, 1))
            else:
                for entries in product(*children):
                    keys, refs = zip(*entries, strict=True)
                    for key, _, degree, sign in radix.slots.choices(
                            i, tree, maps, keys, dummy, set(), set(), scratch):
                        jobs.append((key, refs, degree, sign))
            before, tests, table = len(self.events), 0, []
            for j in reversed(range(len(jobs))):
                key, refs, take, sign = jobs[j]
                if node.edge:
                    x = Literal(0, sign << ((self.m+1)*take), node.edge)
                    if not take:
                        x = self.write(i, j, 0, "skip", x, x)
                else:
                    x = Literal(1, sign)
                for stage, child in enumerate(reversed(refs), start=1):
                    x = self.write(i, j, stage, "mul", child, x)
                for pos, (other, old) in enumerate(table):
                    tests += 1
                    if key == other:
                        table[pos] = key, self.write(i, j, 3, "alt", x, old)
                        break
                else:
                    table.append((key, x))
            # Compute the same price from the last occurrence of each key.
            final = [key for key, _ in table]
            assert len(set(final)) == len(final)
            assert tests == sum(final.index(key)+1 for key, *_ in jobs) - len(final)
            assert len(self.events)-before <= 3*len(jobs)
            self.stats["jobs"] += len(jobs)
            self.stats["tests"] += tests
            self.stats["collisions"] += len(jobs)-len(table)
            self.stats["nodes"] += 1
            tables[i] = table
            return table

        root = visit(len(tree)-1)
        assert len(tables) == len(tree) and [key for key, _ in root] == [initial]
        self.pin(root[0][1])
        r = len(self.events)
        assert len(self.tape) == r*r+2*r+(2*r+1)*(1+self.s+self.k+self.m)
        controls = sum(2*(self.m+j) for j in range(r)) + self.m+r
        assert controls == (2*r+1)*self.m + r*r
        self.stats["selector bits"] += controls
        self.stats["bits"] += len(self.tape)
        self.stats["writes"] += r
        return tables


def check_sorted(edges, n, tree, maps, width, s, stats):
    """Use the default numbering, then compare the masked roots to enumeration."""
    order = sorted(edges)
    out = Writer(order, s, Counter())
    out.compile(tree, maps, width)
    queries, batch = [], []
    bias = 1 << (s-1)
    for mask in product(range(4), repeat=len(order)):
        req = {e for e, v in zip(order, mask) if v & 1}
        allow = {e for e, v in zip(order, mask) if v & 2}
        for weights in (dict.fromkeys(order, 0), dict(zip(order, [128, -128, 7, -9]))):
            queries.append((req, allow, weights))
            batch.append([bit for e in order for bit in
                          (e in req, e in allow, *gate.wires(s, bias+weights[e]))])
    router = routing.Router(s, len(order), batch)
    live, score, mass = router.unpack(router.run(out.tape, len(out.events))[-1])
    family = [set(x) for x in radix.slots.core.matchings(order)
              if radix.slots.core.unique_matching(order, x)]

    def checked(i, required):
        if not required.issubset(order) or not ((live >> i) & 1):
            return None
        return (gate.value((v >> i) & 1 for v in score)-bias,
                gate.value((v >> i) & 1 for v in mass))

    missing = set(combinations(range(n), 2)) - set(order)
    for i, (req, allow, weights) in enumerate(queries):
        feasible = [(sum(weights[e] for e in x), len(x)) for x in family if req <= x <= allow]
        expected = None
        if feasible:
            best = max(w for w, _ in feasible)
            expected = best, sum(1 << ((len(order)+1)*k) for w, k in feasible if w == best)
            stats["feasible"] += 1
        assert checked(i, req) == expected
        stats["sorted outputs"] += 1
        for e in missing:
            assert checked(i, req | {e}) is None and all(e not in x for x in family)
            stats["nonedge rejections"] += 1
            stats["live before guard"] += bool(feasible)


def check(edges, bags, stats):
    n = max((v for bag in bags for v in bag), default=-1) + 1
    tree = radix.normalize(n, edges, bags, [None] + [0]*(len(bags)-1))
    width = max(1, max(len(x.bag) for x in tree))
    maps = radix.fiber.schedule(tree, width)
    m, s = len(edges), max(len(edges).bit_length(), 1)+8
    out = Writer(edges[::-1], s, stats)
    tables = out.compile(tree, maps, width)
    graph, reference = static.compile_tree(tree, maps, width, edges, s, Counter())
    order = sorted(range(len(out.events)), key=out.events.__getitem__)
    assert [out.events[j][-1] for j in order] == [op for op, _, _ in graph.blocks]
    assert len(set(out.events)) == len(order)
    stats["rescheduled"] += sum(i != j for i, j in enumerate(order))
    for i, old in enumerate(reference):
        assert [key for key, _ in tables[i]] == list(old)
        for key, ref in tables[i]:
            if isinstance(ref, int):
                assert order[graph.registers[old[key][0]]] == ref
            else:
                assert ref == Literal(1, 1) and not tree[i].children
            stats["row refs"] += 1

    batch = [[(mask[i] & 1, 1-(mask[i] >> 1), *gate.wires(s, (1 << (s-1))+weights[i]))
              for i in range(m)] for mask in product(range(4), repeat=m)
             for weights in ([0]*m, [128, -128, 7, -9])]
    forward = [[b for record in query for b in record] for query in batch]
    reverse = [[b for record in reversed(query) for b in record] for query in batch]
    router = routing.Router(s, m, reverse)
    cells = router.run(out.tape, len(order))
    expected = [z for _, _, z in graph.blocks] + [next(iter(reference[-1].values()))]
    for start in range(0, len(batch), 64):
        chunk = forward[start:start+64]
        values = graph.run(chunk)
        mask = (1 << len(chunk))-1
        for j, (flag, (w, z)) in zip([*order, -1], expected, strict=True):
            for i, wire in enumerate([flag, *w, *z]):
                assert (cells[j] >> (i*len(batch)+start)) & mask == values[wire]
    stats["trees"] += 1
    stats["outputs"] += len(batch)
    stats["intermediate cells"] += len(order)*len(batch)
    stats["empty programs"] += not order
    stats["joins"] += sum(len(node.children) == 2 for node in tree)
    check_sorted(edges, n, tree, maps, width, s, stats)


def main():
    stats = Counter()
    check([], [()], stats)
    pairs = list(combinations(range(3), 2))
    for mask in range(1 << len(pairs)):
        check([e for i, e in enumerate(pairs) if mask >> i & 1], [range(3)], stats)
    check([(0, 1), (0, 2), (0, 3)], [range(4)], stats)
    check([(0, 1), (2, 3)], [(), (0, 1), (2, 3)], stats)
    check([(0, 2), (1, 2), (0, 3), (1, 3)], [(0, 1), (0, 1, 2), (0, 1, 3)], stats)
    check([(0, 1), (0, 2), (0, 3)], [(0,), (0, 1), (0, 2), (0, 3)], stats)
    assert all(stats[k] for k in ("empty programs", "nonlocal reads", "rescheduled", "joins",
                                  "collisions", "tests", "row refs", "live before guard"))
    assert stats["outputs"] == stats["sorted outputs"]
    print(stats)


if __name__ == "__main__":
    main()
