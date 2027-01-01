"""Compare dense-pair compaction and bit selectors with sorted direct indexing.

The tiny cases pack one assignment per bit of a Python integer. The assembly
cases use one query at a time and pack selector *positions* instead. The two
tape writers share scheduling, literal fields and the transition generator.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

spec = spec_from_file_location("assembly", Path(__file__).with_name("urm-assembly-audit.py"))
assembly = module_from_spec(spec)
spec.loader.exec_module(assembly)
radix, gate = assembly.radix, assembly.gate


def tag(v, pair):
    return gate.wires(v, min(pair)) + gate.wires(v, max(pair))


def orient(circuit, v, pair):
    x, y = (gate.wires(v, a) for a in pair)
    _, keep = circuit.ripple(y, [circuit.xor(b, 1) for b in x], 1)
    code = push(circuit, keep, x+y, y+x)
    assert code == tag(v, pair)
    return code


def equal(circuit, x, y, ones):
    miss = 0
    for a, b in zip(x, y, strict=True):
        miss = circuit.either(miss, circuit.xor(a, b))
    return circuit.xor(miss, ones)


def push(circuit, enable, row, array):
    """Choose between the old array and prepending one record, at fixed capacity."""
    shifted = (row + array)[:len(array)]
    return [circuit.xor(a, circuit.both(enable, circuit.xor(a, b)))
            for a, b in zip(array, shifted, strict=True)]


def layout(vertices, raw, m, s, dense, lanes, stats):
    v, ones = max(1, vertices.bit_length()), (1 << lanes)-1
    w, g = 2*v, len(dense)-m
    circuit = gate.Gates()
    codes = [[b*ones for b in orient(circuit, v, e)] for e in raw]
    assert circuit.count == len(raw)*12*v
    stats["orientation gates"] += lanes*circuit.count
    before = circuit.count
    rows = []
    for e in combinations_with_replacement(range(vertices), 2):
        code = [b*ones for b in tag(v, e)]
        hit = 0
        for candidate in codes:
            hit = circuit.either(hit, equal(circuit, code, candidate, ones))
        rows.append((hit, code, dense[e]))
    assert circuit.count-before == len(dense)*len(raw)*(2*w+2)
    stats["membership gates"] += lanes*(circuit.count-before)
    before = circuit.count
    tags, bank, q, d, prefix = [0]*(m*w), [0]*(m*(s+2)), [0]*m, [0]*m, [0]*g
    for hit, code, row in reversed(rows):
        tags = push(circuit, hit, code, tags)
        bank = push(circuit, hit, row[:-2], bank)
        q = push(circuit, hit, [row[-2]], q)
        d = push(circuit, hit, [row[-1]], d)
        prefix = push(circuit, circuit.xor(hit, ones), [row[0]], prefix)
    cost = circuit.count-before
    assert cost == len(dense)*(1+3*(m*(w+2+s+2)+g))
    stats["compaction gates"] += lanes*cost
    stats["assignments"] += lanes
    return [tags[i:i+w] for i in range(0, len(tags), w)], prefix+bank, q, d


def compare(vertices, raw, s, dense, lanes, stats):
    """Reference uses a set of unordered names and separately sorts both lists."""
    edges = sorted({tuple(sorted(e)) for e in raw})
    missing = sorted(set(dense)-set(edges))
    tags, stream, q, d = layout(vertices, raw, len(edges), s, dense, lanes, stats)
    v, ones = max(1, vertices.bit_length()), (1 << lanes)-1
    assert tags == [[ones*((x >> i) & 1) for x in e for i in range(v)] for e in edges]
    assert stream == [dense[e][0] for e in missing] + [b for e in edges for b in dense[e][:-2]]
    assert q == [dense[e][-2] for e in edges]
    assert d == [dense[e][-1] for e in edges]
    rejected = 0
    for bit in stream[:len(missing)]:
        rejected |= bit
    stats["rejected prefixes"] += rejected.bit_count()
    return tags


def exhaustive():
    stats = Counter()
    for vertices in range(3):
        # Every dense socket and pair of flags, with two biased score bits.
        pairs = list(combinations_with_replacement(range(vertices), 2))
        lanes = 1 << (6*len(pairs))
        ones = (1 << lanes)-1
        # Column i alternates runs of 2^i zeros and 2^i ones.
        columns = [(ones // ((1 << (1 << i))+1)) << (1 << i) for i in range(6*len(pairs))]
        dense = {e: columns[6*i:6*i+6] for i, e in enumerate(pairs)}
        for length in range(4):
            for raw in product(product(range(vertices), repeat=2), repeat=length):
                compare(vertices, raw, 2, dense, lanes, stats)
                stats["lists"] += 1
                stats["duplicates"] += len({frozenset(e) for e in raw}) < length
                stats["reversed endpoints"] += any(x > y for x, y in raw)
    assert stats["duplicates"] and stats["reversed endpoints"] and stats["rejected prefixes"]
    print("Exhaustive", stats)


def check_orientation():
    trials = 0
    for v in (*range(1, 8), 8, 16, 32, 64, 128, 256):
        words = range(1 << v) if v < 8 else (0, 1, (1 << (v-1))-1, 1 << (v-1), (1 << v)-1)
        circuit = gate.Gates()
        for pair in product(words, repeat=2):
            orient(circuit, v, pair)
            trials += 1
        assert circuit.count == len(words)**2*12*v
    print("Endpoint comparisons", trials)


def attempt_bits(b):
    log = (b+1).bit_length()-1
    state = (log+3)*(15*b+2)
    branches = (log+4)*(7*b+1)+1
    return 2*state+branches


def columns(width, words):
    return [gate.value(x[i] for x in words) for i in range(width)]


class BitWriter(assembly.Writer):
    def __init__(self, edges, s, v, tags, r, h, stats):
        super().__init__(edges, s, stats)
        self.v, self.h = v, h
        self.edge_cols = columns(2*v, tags)
        self.reg_cols = columns(self.h, [gate.wires(self.h, i) for i in range(r)])

    def select(self, candidates, size, word, enabled, kind):
        # A parallel equality and enable AND even for an inactive selector.
        ones = (1 << size)-1
        circuit = gate.Gates()
        hits = equal(circuit, (x & ones for x in candidates), (b*ones for b in word), ones)
        controls = circuit.both(hits, enabled*ones)
        self.tape.extend(gate.wires(size, controls))
        self.stats[kind+" gates"] += size*circuit.count
        self.stats[kind+" disabled"] += size*(not enabled)

    def pin(self, x):
        j = len(self.events)
        register = isinstance(x, int)
        offset = 0
        if register:
            assert 0 <= x < j
            offset = j-1-x
            x = assembly.Literal(0, 0)
        self.tape.append(x.live)
        self.tape.extend(gate.wires(self.s, 1 << (self.s-1)))
        self.tape.extend(gate.wires(self.k, x.residue))
        self.select(self.edge_cols, self.m, tag(self.v, x.edge or (0, 0)), x.edge is not None, "edge")
        self.select(self.reg_cols, j, gate.wires(self.h, offset), register, "register")
        self.stats["pins"] += 1


def check(edges, bags, stats):
    n = max((v for bag in bags for v in bag), default=-1)+1
    tree = radix.normalize(n, edges, bags, [None]+[0]*(len(bags)-1))
    width = max(1, max(len(x.bag) for x in tree))
    maps = radix.fiber.schedule(tree, width)
    raw = [node.edge for node in tree if node.edge]
    order = sorted(edges)
    assert sorted(raw) == order
    m, v = len(order), max(1, n.bit_length())
    s = max(1, m.bit_length())+8
    pairs = list(combinations_with_replacement(range(n), 2))
    for mask in product(range(4), repeat=m):
        req = {e for i, e in enumerate(order) if mask[i] & 1}
        allow = {e for i, e in enumerate(order) if mask[i] & 2}
        for weights in (dict.fromkeys(order, 0), dict(zip(order, [128, -128, 7, -9]))):
            dense = {e: [int(e in req), int(e in allow),
                         *gate.wires(s, (1 << (s-1))+weights.get(e, -1)),
                         int(e in order and e not in allow), int(e in order and e not in req)]
                     for e in pairs}
            tags = compare(n, raw, s, dense, 1, stats)
    expected = assembly.Writer(order, s, Counter())
    expected.compile(tree, maps, width)
    r = len(expected.events)
    # Use the common width known before the assembler chooses any registers.
    D, A = len(tree), attempt_bits(width)
    h = (3*D).bit_length()+A
    assert r <= (3*D << A) <= 1 << h
    local = Counter()
    actual = BitWriter(order, s, v, tags, r, h, local)
    actual.compile(tree, maps, width)
    assert actual.events == expected.events and actual.tape == expected.tape
    assert local["pins"] == 2*r+1
    assert local["edge gates"] == (2*r+1)*m*(4*v+2)
    assert local["register gates"] == r*r*(2*actual.h+2)
    cap = (2*(3*D)+1)*m*(4*v+2) + (3*D)**2*(2*h+2)
    assert local["edge gates"] + local["register gates"] <= cap << (2*A)
    assert len(raw) <= D and len(pairs) <= n*n
    bound = 12*v*D + n*n*(D*(4*v+2)+1+3*(m*(2*v+2+s+2)+n*n))
    exact = 12*v*len(raw) + len(pairs)*(len(raw)*(4*v+2)+1+3*(m*(2*v+2+s+2)+len(pairs)-m))
    assert exact <= bound
    stats.update(local)
    stats["trees"] += 1
    stats["zero-step programs"] += r == 0
    stats["out-of-order lists"] += raw != order


def main():
    check_orientation()
    exhaustive()
    stats = Counter()
    check([], [()], stats)
    pairs = list(combinations(range(3), 2))
    for mask in range(1 << len(pairs)):
        check([e for i, e in enumerate(pairs) if mask >> i & 1], [range(3)], stats)
    check([(0, 1), (0, 2), (0, 3)], [range(4)], stats)
    check([(0, 1), (2, 3)], [(), (0, 1), (2, 3)], stats)
    check([(0, 2), (1, 2), (0, 3), (1, 3)], [(0, 1), (0, 1, 2), (0, 1, 3)], stats)
    check([(0, 1), (0, 2), (0, 3)], [(0,), (0, 1), (0, 2), (0, 3)], stats)
    assert (stats["trees"], stats["assignments"], stats["writes"]) == (13, 1052, 3099)
    assert stats["edge disabled"] and stats["register disabled"]
    print("Assembly", stats)


if __name__ == "__main__":
    main()
