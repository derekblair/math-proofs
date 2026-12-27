"""Compare a binary register clock and linker to the integer assembler.

The writers share normalization, slot transitions and literal conventions.
This replay groups by encoded keys and retains the old clock bits as each
new reference. Its selector decoder takes the linker's output directly.
The script examples use already canonical Python key tags as payloads.
This checks field boundaries and action groups, leaving the generation
and canonicalization of raw rows outside this comparison.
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


def script(tree, tables, maps, b, v, s, m, stats):
    """Write local groups from the integer assembler's child labels."""
    tape = bytearray()
    w, k = 2*v, (m+1)**2
    seed_width = 2+w+s+k
    limit = (keys.key_limit(b) + seed_width + 10) << layout.attempt_bits(b)
    weights = {node.edge: 0 for node in tree if node.edge}

    def tag(n):
        return bytes([1])*n + bytes([0])

    def visit(i):
        node = tree[i]
        arity = len(node.children)
        tape.extend((arity > 0, arity == 2))
        for j in node.children:
            visit(j)
        start = len(tape)
        payloads = []

        def groups(rest, states):
            if rest:
                labels = tables[rest[0]]
                return tag(len(labels)) + b"".join(
                    groups(rest[1:], states+(key,)) for key, _ in labels)
            if states:
                choices = list(radix.slots.choices(
                    i, tree, maps, states, weights, set(), set(), Counter()))
            else:
                choices = [(((radix.slots.OFF,)*b, ()), 0, 0, 1)]
            seeds = bytearray(tag(len(choices)))
            for key, score, take, sign in choices:
                payloads.append(keys.tag(key))
                seeds.extend((node.edge is not None, take))
                seeds.extend(layout.tag(v, node.edge) if node.edge else [0]*w)
                seeds.extend(gate.wires(s, score+(1 << (s-1))))
                seeds.extend(gate.wires(k, sign << ((m+1)*take)))
            return seeds

        actions = groups(node.children, ())
        tape.extend(tag(len(payloads)))
        tape.extend(b"".join(payloads))
        tape.extend(actions)
        # Each non-root series costs one mark in its parent and one terminator.
        sizes = [len(tables[j]) for j in node.children]
        nested = sum(sizes[:1]) + (sizes[0]*sizes[1] if arity == 2 else 0)
        cost = 4 + 2*nested + len(payloads)*(seed_width+2) + sum(map(len, payloads))
        assert len(tape)-start+2 == cost <= limit
        stats["script nodes"] += 1
        stats["seed fields"] += len(payloads)
        stats["script bits"] += cost

    before = stats["script bits"]
    visit(len(tree)-1)
    assert len(tape) == stats["script bits"]-before <= len(tree)*limit
    return tape


def parse(tape, depth, b, v, s, m):
    """Consume a single script without consulting the graph or child tables."""
    pos = 0

    def pull(n):
        nonlocal pos
        pos += n
        assert pos <= len(tape)
        return tape[pos-n:pos]

    def count():
        n = 0
        while pull(1)[0]:
            n += 1
        return n

    def payload():
        start = pos
        a, d = count(), count()
        width = max(7*b+1, b+a+d+1).bit_length()
        pull(2*b+d+width*(b+3*d))
        return bytes(tape[start:pos])

    def groups(level):
        if level:
            return [groups(level-1) for _ in range(count())]
        edge, take = pull(2)
        code = list(pull(2*v))
        assert edge or not (take or any(code))
        base = [1-edge, *pull(s), *pull((m+1)**2)]
        return take, Source(base, code if edge else None)

    def visit(fuel):
        assert fuel > 0
        arity = {(0, 0): 0, (1, 0): 1, (1, 1): 2}[tuple(pull(2))]
        children = [visit(fuel-1) for _ in range(arity)]
        return children, [payload() for _ in range(count())], groups(arity+1)

    result = visit(depth)
    return result, pos, tape[pos:]


def attach(children, groups, refs=()):
    """Retain empty child groups so later seed positions cannot slide."""
    if not children:
        yield refs, groups
        return
    for (_, _, ref), sub in zip(children[0], groups, strict=True):
        yield from attach(children[1:], sub, refs+(ref,))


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

    def compile(self, tree, maps, width, data):
        tables = {}
        initial = (radix.slots.OFF,)*width, ()
        weights = dict.fromkeys(self.edges, 0)

        def visit(i, data):
            node = tree[i]
            subtrees, payloads, groups = data
            children = [visit(j, sub) for j, sub in zip(node.children, subtrees, strict=True)]
            jobs = []
            expected = product(*children)
            for entries, (refs, seeds) in zip(expected, attach(children, groups), strict=True):
                if entries:
                    _, states, direct = zip(*entries, strict=True)
                    assert refs == direct
                    choices = radix.slots.choices(i, tree, maps, states, weights, set(), set(), Counter())
                    self.stats["child groups"] += 1
                    self.stats["empty child groups"] += not seeds
                else:
                    choices = [(initial, 0, 0, 1)]
                for (key, _, degree, sign), (take, x) in zip(choices, seeds, strict=True):
                    assert degree == take
                    assert x == self.literal(int(node.edge is None), sign << ((self.m+1)*take), node.edge)
                    jobs.append((key, refs, take, x))
            rows = []
            for bits, (key, refs, take, x) in zip(reversed(payloads), reversed(jobs), strict=True):
                assert bits == keys.tag(key)
                if x.edge is not None and not take:
                    x = self.write("skip", x, x)
                for child in reversed(refs):
                    x = self.write("mul", child, x)
                pos = self.scan(bits, rows)
                if pos == len(rows):
                    rows.append((bits, key, x))
                else:
                    tag, old, y = rows[pos]
                    rows[pos] = tag, old, self.write("alt", x, y)
            tables[i] = rows
            return rows

        root = visit(len(tree)-1, data)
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
    expected = assembly.Writer(sorted(edges), s, Counter())
    tables = expected.compile(tree, maps, b)
    tape = script(tree, tables, maps, b, v, s, m, local)
    suffix = bytearray([1, 1, 0, 0, 1, 0, 1]) + tape
    data, reads, rest = parse(tape + suffix, D, b, v, s, m)
    assert reads == len(tape) and rest == suffix
    assert local["script nodes"] == D and local["seed fields"] == expected.stats["jobs"]
    actual = Writer(sorted(edges), s, v, h, local)
    rows = actual.compile(tree, maps, b, data)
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
    assert stats["empty child groups"] and stats["script bits"]
    print("Assembly", stats)


if __name__ == "__main__":
    main()
