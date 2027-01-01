"""Write slotted preorder on one persistent head by visiting right before left.

Share the allocator's circuits and normalization. Compare with its forward
translator and, on the allocation suite, the independent bag-map encoding.
The input parse supplies a typed tree. Its storage and circuit internals
are outside the output head measurements.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from unittest.mock import patch


def load(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(f"urm-{name}-audit.py"))
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


alloc = load("allocation")
forward = alloc.translate


class Stamp:
    def __init__(self, suffix, seed):
        self.live = deque(suffix)
        self.free = deque(seed)
        self.peak = len(suffix)+len(seed)
        self.cost = self.probes = self.addresses = 0

    def put(self, x):
        if self.free:
            self.free.popleft()
        self.live.appendleft(x)
        self.cost += 2
        self.peak = max(self.peak, len(self.live)+len(self.free))

    def word(self, bits):
        for bit in reversed(bits):
            self.put(bit)

    def address(self, bus):
        unread, spent = deque(bus), deque()
        self.addresses += 1
        self.put(0)
        while unread:
            x = unread.popleft()
            spent.appendleft(x)
            self.probes += 1
            self.cost += 4
            if x:
                break
            self.put(1)
        self.cost += 1
        assert len(unread)+len(spent) == len(bus)
        return bytes(unread), bytes(spent)

    def check(self, expected, suffix, seed, probes, count):
        n = len(expected)
        assert bytes(self.live) == bytes(expected)+bytes(suffix)
        assert bytes(self.free) == seed[n:]
        assert self.peak == len(suffix)+max(len(seed), n)
        assert (self.probes, self.addresses) == (probes, count)
        assert self.cost == 4*probes+2*n+count


def synthetic():
    stats = Counter()
    tails = [bytes(xs) for n in range(4) for xs in product(range(2), repeat=n)]
    for n in range(9):
        for bits in product(range(2), repeat=n):
            bus = bytes(bits)
            zeros = bus.find(1) if 1 in bus else n
            probes = min(zeros+1, n)
            expected = alloc.producer.unary(zeros)
            for tail, seed in product(tails, [*tails, bytes([1, 0])*6]):
                out = Stamp(tail, seed)
                rest, spent = out.address(bus)
                assert rest == bus[probes:] and spent == bus[:probes][::-1]
                out.check(expected, tail, seed, probes, 1)
                stats.update(cases=1, empty=not bus, absent=not any(bus),
                             multiple=sum(bus) > 1, probes=probes, work=out.cost)
    assert stats["cases"] == 511*15*16
    print("Arbitrary address buses", stats)


def parse(bits, v, depth):
    src = deque(bits)

    def read(n):
        return bytes(src.popleft() for _ in range(n))

    def node(fuel):
        assert fuel > 0
        a, c = read(2)
        if not a:
            return (a, c), (), [node(fuel-1) for _ in range(2*c)]
        if c:
            return (a, c), (read(v), read(v)), [node(fuel-1)]
        return (a, c, src.popleft()), (read(v),), [node(fuel-1)]

    tree = node(depth)
    return tree, bytes(src)


def write(tree, v, b, out):
    circuit = alloc.gate.Gates()
    empty = [0]*(v+1)
    observed = Counter()

    def lookup(bank, key):
        bus = alloc.address(circuit, bank, key)
        assert sum(bus) == 1
        if key is None and any(row[0] for row in bank[bus.index(1)+1:]):
            observed["holes filled"] += 1
        return bus

    def visit(node, bank):
        header, fields, children = node
        observed["nodes"] += 1
        if not fields:
            if children:
                observed["joins"] += 1
                visit(children[1], bank)
                visit(children[0], bank)
            else:
                assert all(not row[0] for row in bank)
        elif len(fields) == 2:
            x, y = fields
            visit(children[0], bank)
            out.word(y)
            out.word(x)
            out.address(lookup(bank, y))
            out.address(lookup(bank, x))
            observed["edges"] += 1
        else:
            drop, word = header[2], fields[0]
            bus = lookup(bank, None if drop else word)
            replace = [1, *word] if drop else empty
            updated = [alloc.layout.push(circuit, hot, replace, row)
                       for hot, row in zip(bus, bank, strict=True)]
            visit(children[0], updated)
            out.address(bus)
            observed["single"] += 1
        out.word(header)

    visit(tree, [empty]*b)
    observed["gates"] = circuit.count
    return observed


def compare(bits, v, b, depth, totals):
    expected, suffix, ref = forward(bits, v, b, depth)
    tree, rest = parse(bits, v, depth)
    assert suffix == rest and ref["inputs"]+len(rest) == len(bits)
    n, probes = len(expected), ref["tag probes"]
    seed = bytes([0, 1, 1, 0])*(n//4+2)
    for tail, dirt in ((b"", b""), (rest, seed[:n//2]), (rest, seed)):
        out = Stamp(tail, dirt)
        seen = write(tree, v, b, out)
        assert all(seen[k] == ref[k] for k in ("nodes", "joins", "holes filled", "gates"))
        count = seen["single"]+2*seen["edges"]
        assert count <= probes <= b*count
        assert n == 2*depth+seen["single"]+2*v*seen["edges"]+probes
        out.check(expected, tail, dirt, probes, count)
    gates = seen["gates"]
    fee = gates+out.cost
    old = ref["inputs"]+gates+probes+n
    delta = fee-(gates+probes)
    assert delta == 3*probes+2*n+count
    totals.update(trees=1, nodes=depth, joins=seen["joins"], holes=seen["holes filled"],
                  addresses=count, probes=probes, outline=n, gates=gates, work=fee,
                  increment=delta, following_input=ref["inputs"]+fee, allocation=old)
    return expected, suffix, ref


def normalized():
    stats = Counter()

    def check(*args):
        return compare(*args, stats)

    with patch.object(alloc, "translate", check):
        alloc.main()
    assert stats["trees"] == 166 and stats["holes"] and stats["joins"]
    print("Allocation suite, one bill per tree", stats)


def direct():
    stats = Counter()
    for edges, bags in load("feed-load").fixtures():
        q = max((x for bag in bags for x in bag), default=-1)+1
        tree = alloc.radix.normalize(q, edges, bags, [None]+[0]*(len(bags)-1))
        b = max(1, max(len(node.bag) for node in tree))
        v, s = max(1, q.bit_length()), max(1, len(edges).bit_length())+8
        prefix = alloc.named(tree, v, len(tree)-1)
        dense = bytes(q*(q+1)//2*(4+s))
        _, rest, _ = compare(prefix+dense, v, b, len(tree), stats)
        assert rest == dense
    assert (stats["trees"], stats["nodes"], stats["allocation"]) == (13, 129, 9522)
    print("Direct allocator inputs", stats)


def named():
    """Stop each named fixture at translation, before the interpreter."""
    index = load("raw-index")
    original, stats = index.named, Counter()

    class Translated(Exception):
        pass

    class Complete(Exception):
        pass

    def intercept(*args):
        compare(*args, stats)
        raise Translated

    def inspect(*args, **kwargs):
        with patch.object(index.delivery.allocation, "translate", intercept):
            try:
                original(*args, **kwargs)
            except Translated:
                if stats["trees"] == 9:
                    raise Complete from None
            else:
                raise AssertionError("missing translation")

    with patch.object(index, "named", inspect):
        try:
            index.assembled()
        except Complete:
            pass
    assert (stats["trees"], stats["nodes"], stats["allocation"]) == (9, 78, 3862)
    print("Named allocator inputs", stats)


if __name__ == "__main__":
    synthetic()
    normalized()
    direct()
    named()
