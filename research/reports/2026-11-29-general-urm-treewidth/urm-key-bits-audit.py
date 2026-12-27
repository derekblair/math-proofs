"""Compare row encodings and the actual right-fold insertion order.

The fixtures and local jobs come from the slot model. The equality test
and the decoder below use only bit strings and the bag width.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path

spec = spec_from_file_location("assembly", Path(__file__).with_name("urm-assembly-audit.py"))
assembly = module_from_spec(spec)
spec.loader.exec_module(assembly)
radix, gate = assembly.radix, assembly.gate


def key_limit(b):
    return 11*b + 2 + 10*b*(7*b+1).bit_length()


def encode(b, row):
    n, m, active, covered, ends, flags, ranks = row
    width = max(7*b+1, b+n+m+1).bit_length()
    bits = bytearray([1]*n + [0] + [1]*m + [0])
    bits.extend(active)
    bits.extend(covered)
    for pair in ends:
        for x in pair:
            assert 0 <= x < b+n
            bits.extend(gate.wires(width, x))
    bits.extend(flags)
    for x in ranks:
        assert 0 <= x <= b+m
        bits.extend(gate.wires(width, x))
    assert len(bits) == n+2*m+2*b+2+(b+3*m)*width
    if max(n, m) <= 3*b:
        assert len(bits) <= key_limit(b)
    return bytes(bits)


def decode(b, bits):
    source = iter(bits)

    def size():
        n = 0
        while next(source):
            n += 1
        return n

    n, m = size(), size()
    return decode_fields(b, n, m, source)


def decode_fields(b, n, m, fixed):
    """Use supplied dimensions when the word reader has consumed both tags."""
    source = iter(fixed)

    def read(k):
        return tuple(next(source) for _ in range(k))

    w = max(7*b+1, b+n+m+1).bit_length()
    a, d = read(b), read(b)
    p = tuple((gate.value(read(w)), gate.value(read(w))) for _ in range(m))
    f = read(m)
    r = tuple(gate.value(read(w)) for _ in range(b+m))
    assert next(source, None) is None
    return n, m, a, d, p, f, r


def tag(key):
    bag, edges = key
    b = len(bag)
    private = radix.slots.ghosts(edges)
    assert private == set(range(-len(private), 0))
    assert max(len(edges), len(private)) <= 3*b

    def name(x):
        return x if x >= 0 else b-1-x

    row = (len(private), len(edges), tuple(int(r >= 0) for r, _ in bag),
           tuple(d for _, d in bag), tuple((name(x), name(y)) for x, y, _, _ in edges),
           tuple(f for *_, f in edges),
           tuple(max(0, r) for r, _ in bag) + tuple(r for _, _, r, _ in edges))
    bits = encode(b, row)
    assert decode(b, bits) == row
    return bits


def compare(x, y):
    mismatch, gates = int(len(x) != len(y)), 0
    for a, b in zip(x, y):
        mismatch |= a ^ b
        gates += 2
    assert gates == 2*min(len(x), len(y))
    return mismatch ^ 1, gates+1


def scan(key, table, stats):
    x = tag(key)
    for i, (y, other) in enumerate(table):
        hit, cost = compare(x, y)
        assert bool(hit) == (key == other)
        assert cost <= 2*key_limit(len(key[0]))+1
        stats["gates"] += cost
        stats["tests"] += 1
        stats["unequal lengths"] += len(x) != len(y)
        if hit:
            return i
    return len(table)


def check(edges, bags, stats):
    n = max((v for bag in bags for v in bag), default=-1)+1
    tree = radix.normalize(n, edges, bags, [None]+[0]*(len(bags)-1))
    b = max(1, max(len(x.bag) for x in tree))
    maps = radix.fiber.schedule(tree, b)
    writer = assembly.Writer(edges, max(1, len(edges).bit_length())+8, Counter())
    expected = writer.compile(tree, maps, b)
    root = ((radix.slots.OFF,)*b, ())
    tables, dummy = [], dict.fromkeys(edges, 0)
    start = stats["tests"]
    for i, node in enumerate(tree):
        jobs = []
        for children in product(*(tables[j] for j in node.children)):
            if not children:
                jobs.append(root)
            else:
                keys = tuple(k for _, k in children)
                jobs.extend(k for k, *_ in radix.slots.choices(
                    i, tree, maps, keys, dummy, set(), set(), Counter()))
        table = []
        for key in reversed(jobs):
            if scan(key, table, stats) == len(table):
                table.append((tag(key), key))
            else:
                stats["hits"] += 1
        assert [k for _, k in table] == [k for k, _ in expected[i]]
        tables.append(table)
        stats["nodes"] += 1
    assert stats["tests"]-start == writer.stats["tests"]
    before = stats["gates"]
    assert scan(root, tables[-1], stats) == 0
    assert stats["gates"]-before <= len(tables[-1])*(2*key_limit(b)+1)
    stats["root tests"] += 1


def raw_rows():
    """Also test ranks of inactive slots, oriented pairs and empty domains."""
    count = 0
    for b in range(2):
        seen = set()
        for n, m in product(range(2), range(3)):
            for a, d, ends, flags, ranks in product(
                    product(range(2), repeat=b), product(range(2), repeat=b),
                    product(product(range(b+n), repeat=2), repeat=m),
                    product(range(2), repeat=m), product(range(b+m+1), repeat=b+m)):
                row = n, m, a, d, ends, flags, ranks
                bits = encode(b, row)
                assert decode(b, bits) == row and bits not in seen
                seen.add(bits)
                count += 1
    return count


def main():
    stats = Counter({"raw rows": raw_rows()})
    check([], [()], stats)
    pairs = list(combinations(range(3), 2))
    for mask in range(1 << len(pairs)):
        check([e for i, e in enumerate(pairs) if mask >> i & 1], [range(3)], stats)
    check([(0, 1), (0, 2), (0, 3)], [range(4)], stats)
    check([(0, 1), (2, 3)], [(), (0, 1), (2, 3)], stats)
    check([(0, 2), (1, 2), (0, 3), (1, 3)], [(0, 1), (0, 1, 2), (0, 1, 3)], stats)
    check([(0, 1), (0, 2), (0, 3)], [(0,), (0, 1), (0, 2), (0, 3)], stats)
    assert stats["tests"]-stats["root tests"] == 81990 and stats["hits"] == 59
    print(stats)


if __name__ == "__main__":
    main()
