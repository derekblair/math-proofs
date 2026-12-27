"""Compare a binary register clock and linker to the integer assembler.

The writers share normalization, slot transitions and literal conventions.
This replay groups by encoded keys and retains the old clock bits as each
new reference. Its selector decoder takes the linker's output directly.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path
from typing import NamedTuple


def load(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(f"urm-{name}-audit.py"))
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


layout, keys = load("layout"), load("key-bits")
assembly, radix, gate = layout.assembly, layout.radix, layout.gate


def link(circuit, clock, enabled, address):
    inv = [circuit.xor(b, 1) for b in address]
    low, carry = circuit.ripple(clock, inv, 0)
    live = circuit.both(enabled, carry)
    return live, circuit.mask(live, low)


def advance(circuit, clock):
    return circuit.ripple(clock, [0]*len(clock), 1)


def boundary():
    stats = Counter()
    for h in (*range(8), 8, 16, 32, 64, 128, 256, 1024):
        cap = 1 << h
        words = range(cap) if h < 8 else (0, 1, cap//2-1, cap//2, cap-2, cap-1)
        circuit = gate.Gates()
        for k in words:
            clock = gate.wires(h, k)
            nxt, carry = advance(circuit, clock)
            assert gate.value(nxt) + carry*cap == k+1
            stats["increments"] += 1
            stats["overflow"] += carry
            for i, enabled in product((*words, cap, cap+1), (0, 1)):
                # Out-of-width names encode the off source, never a wrapped address.
                use, bits = (enabled, gate.wires(h, i)) if i < cap else (0, [0]*h)
                live, low = link(circuit, clock, use, bits)
                valid = enabled and i < k
                assert live == valid and gate.value(low) == (k-1-i if valid else 0)
                stats["links"] += 1
                stats["equal"] += enabled and k == i
                stats["future"] += enabled and k < i < cap
                stats["out of width"] += enabled and i >= cap
        assert circuit.count == len(words)*(5*h + 2*(len(words)+2)*(7*h+1))
    print("Boundary", stats)


class Source(NamedTuple):
    base: list[int]
    edge: list[int] | None = None
    reg: list[int] | None = None


class Writer(layout.BitWriter):
    def __init__(self, edges, s, v, h, stats):
        tags = [layout.tag(v, e) for e in edges]
        super().__init__(edges, s, v, tags, 0, h, stats)
        self.circuit = gate.Gates()
        self.clock = [0]*h
        self.off = self.literal(0, 0)

    def literal(self, live, residue, edge=None):
        base = [live] + gate.wires(self.s, 1 << (self.s-1)) + gate.wires(self.k, residue)
        return Source(base, layout.tag(self.v, edge) if edge else None)

    def pin(self, x):
        use, offset = link(self.circuit, self.clock, x.reg is not None, x.reg or [0]*self.h)
        assert use == (x.reg is not None)
        self.tape.extend(x.base)
        self.select(self.edge_cols, self.m, x.edge or [0]*(2*self.v), x.edge is not None, "edge")
        self.select(self.reg_cols, len(self.events), offset, use, "register")
        self.stats["pins"] += 1
        self.stats["nonlocal"] += use and any(offset)

    def write(self, op, x, y):
        self.tape.extend((op == "skip", op == "alt"))
        self.pin(x)
        self.pin(y)
        old = self.clock
        self.clock, overflow = advance(self.circuit, old)
        assert not overflow
        # Extend the parallel selector columns using the same available word.
        j = len(self.events)
        self.reg_cols = [col | (b << j) for col, b in zip(self.reg_cols, old, strict=True)]
        self.events.append(op)
        self.stats[op] += 1
        return self.off._replace(reg=old)

    def scan(self, bits, rows):
        for j, (tag, _, _) in enumerate(rows):
            hit, price = keys.compare(bits, tag)
            self.stats["key gates"] += price
            self.stats["probes"] += 1
            if hit:
                return j
        return len(rows)

    def compile(self, tree, maps, width):
        tables = {}
        initial = (radix.slots.OFF,)*width, ()
        weights = dict.fromkeys(self.edges, 0)

        def visit(i):
            node = tree[i]
            children = [visit(j) for j in node.children]
            jobs = [] if children else [(initial, (), 0, 1)]
            if children:
                for entries in product(*children):
                    _, states, refs = zip(*entries, strict=True)
                    for key, _, take, sign in radix.slots.choices(
                            i, tree, maps, states, weights, set(), set(), Counter()):
                        jobs.append((key, refs, take, sign))
            rows = []
            for key, refs, take, sign in reversed(jobs):
                x = self.literal(int(node.edge is None), sign << ((self.m+1)*take), node.edge)
                if node.edge and not take:
                    x = self.write("skip", x, x)
                for child in reversed(refs):
                    x = self.write("mul", child, x)
                bits = keys.tag(key)
                pos = self.scan(bits, rows)
                if pos == len(rows):
                    rows.append((bits, key, x))
                else:
                    tag, old, y = rows[pos]
                    rows[pos] = tag, old, self.write("alt", x, y)
            tables[i] = rows
            return rows

        root = visit(len(tree)-1)
        pos = self.scan(keys.tag(initial), root)
        self.pin(root[pos][2] if pos < len(root) else self.off)
        return tables


def check(edges, bags, stats):
    n = max((v for bag in bags for v in bag), default=-1)+1
    tree = radix.normalize(n, edges, bags, [None]+[0]*(len(bags)-1))
    b = max(1, max(len(x.bag) for x in tree))
    maps = radix.fiber.schedule(tree, b)
    m, v = len(edges), max(1, n.bit_length())
    s, D, A = max(1, m.bit_length())+8, len(tree), layout.attempt_bits(b)
    h = (3*D).bit_length()+A
    local = Counter()
    actual = Writer(sorted(edges), s, v, h, local)
    rows = actual.compile(tree, maps, b)
    expected = assembly.Writer(sorted(edges), s, Counter())
    tables = expected.compile(tree, maps, b)
    assert actual.tape == expected.tape
    assert actual.events == [event[-1] for event in expected.events]
    assert rows.keys() == tables.keys()
    for i, table in tables.items():
        for (_, key, ref), (label, source) in zip(rows[i], table, strict=True):
            assert key == label
            if isinstance(source, int):
                assert ref == actual.off._replace(reg=gate.wires(h, source))
            else:
                assert ref == actual.literal(*source)
            stats["rows"] += 1
    r = len(expected.events)
    assert gate.value(actual.clock) == r <= (3*D << A) < 1 << h
    assert local["pins"] == 2*r+1
    assert local["probes"] == expected.stats["tests"]+1
    assert local["edge gates"] == (2*r+1)*m*(4*v+2)
    assert local["register gates"] == r*r*(2*h+2)
    assert actual.circuit.count == (2*r+1)*(7*h+1) + r*5*h
    assert actual.circuit.count <= ((6*D+1)*(7*h+1) + 3*D*5*h) << A
    stats.update(local)
    stats["trees"] += 1
    stats["empty"] += not r
    stats["bits"] += len(actual.tape)
    stats["writes"] += r
    stats["link and clock gates"] += actual.circuit.count


def main():
    boundary()
    stats = Counter()
    check([], [()], stats)
    pairs = list(combinations(range(3), 2))
    for mask in range(1 << len(pairs)):
        check([e for i, e in enumerate(pairs) if mask >> i & 1], [range(3)], stats)
    check([(0, 1), (0, 2), (0, 3)], [range(4)], stats)
    check([(0, 1), (2, 3)], [(), (0, 1), (2, 3)], stats)
    check([(0, 2), (1, 2), (0, 3), (1, 3)], [(0, 1), (0, 1, 2), (0, 1, 3)], stats)
    check([(0, 1), (0, 2), (0, 3)], [(0,), (0, 1), (0, 2), (0, 3)], stats)
    assert all(stats[k] for k in ("skip", "mul", "alt", "nonlocal", "empty"))
    assert (stats["trees"], stats["writes"], stats["bits"]) == (13, 3099, 2535957)
    print("Assembly", stats)


if __name__ == "__main__":
    main()
