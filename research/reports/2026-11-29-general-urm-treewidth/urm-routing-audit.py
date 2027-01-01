"""Read flat programs as bits and compare every cell with the original Boolean DAG."""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path

spec = spec_from_file_location("static", Path(__file__).with_name("urm-static-audit.py"))
static = module_from_spec(spec)
spec.loader.exec_module(static)
radix, gate = static.radix, static.gate


def assemble(graph, root, m, s):
    """Translate the static audit's wire and register references once per tree."""
    h = (m+1)**2
    zero = gate.wires(s, 1 << (s-1))
    tape = bytearray()

    def pin(ref, j, skip=False):
        reg = edge = None
        if isinstance(ref, int):
            reg = ref
            assert 0 <= reg < j
            base = [0, *zero] + [0]*h
        else:
            flag, (score, residue) = ref
            if flag >= 2:
                edge, offset = divmod(flag-2, s+2)
                assert edge < m and offset == 1-skip
                if not skip:
                    assert list(score) == list(range(flag+1, flag+s+1))
                    score = zero
                flag = 0
            base = [flag, *score, *residue]
            assert len(base) == 1+s+h and all(bit in (0, 1) for bit in base)
        tape.extend(base)
        tape.extend(i == edge for i in range(m))
        tape.extend(i == reg for i in range(j))

    for j, (op, refs, _) in enumerate(graph.blocks):
        assert op in ("skip", "alt", "mul")
        tape.extend((op == "skip", op == "alt"))
        pin(refs[0], j, op == "skip")
        pin(refs[-1], j, op == "skip")
    r = len(graph.blocks)
    pin(graph.pin(root), r)
    assert len(tape) == r*r + 2*r + (2*r+1)*(1+s+h+m)
    return tape


class Router(gate.Gates):
    """Each circuit wire holds a bit per query. A cell packs adjacent wire columns."""

    def __init__(self, s, m, batch):
        super().__init__()
        self.s, self.m, self.h = s, m, (m+1)**2
        self.c = 1+s+self.h
        self.lanes = len(batch)
        self.ones = (1 << self.lanes)-1
        inputs = [gate.value(bits) for bits in zip(*batch, strict=True)]
        assert len(inputs) == m*(2+s)
        self.required = inputs[::2+s]
        self.take = [self.pack(inputs[i+1:i+2+s]) for i in range(0, len(inputs), 2+s)]
        self.ties = 0

    def pack(self, bus):
        return sum(b << (i*self.lanes) for i, b in enumerate(bus))

    def unpack(self, x):
        bits = [(x >> (i*self.lanes)) & self.ones for i in range(self.c)]
        return bits[0], bits[1:1+self.s], bits[1+self.s:]

    def mux(self, flag, x, y):
        """All lanes see the same tape bit. Count three gates per wire."""
        self.count += 3*self.c
        return y ^ (-flag & (x ^ y))

    def route(self, selectors, cells, base):
        for bit, cell in zip(reversed(selectors), reversed(cells), strict=True):
            base = self.mux(bit, cell, base)
        return base

    def fetch(self, pin, stack):
        base, edges, regs = pin
        residue = base & ~((1 << ((1+self.s)*self.lanes))-1)
        take = self.route(edges, [x | residue for x in self.take], base)
        return self.route(regs, stack, take)

    def skip(self, pin):
        base, edges, _ = pin
        data = base & ~self.ones
        raw = self.route(edges, [x | data for x in self.required], base)
        return self.xor(raw, self.ones)

    def select(self, flag, x, y):
        return [self.xor(b, self.both(flag, self.xor(a, b))) for a, b in zip(x, y, strict=True)]

    def wins(self, x, y):
        return self.ripple(x, [self.xor(b, self.ones) for b in y], self.ones)[1]

    def arithmetic(self, x, y, alt):
        a, w, u = self.unpack(x)
        b, v, z = self.unpack(y)
        low, _ = self.ripple(w, v)
        biased, _ = self.ripple(low, [0]*(self.s-1) + [self.ones])
        mul = self.pack([self.both(a, b), *biased, *self.multiply(u, z)])
        left, right = self.wins(w, v), self.wins(v, w)
        both = self.select(left, w, v) + self.combine(left, right, u, z)
        first = self.select(a, both, v+z)
        best = self.pack([self.either(a, b), *self.select(b, first, w+u)])
        if alt:
            self.ties += (a & b & left & right).bit_count()
        return self.mux(alt, best, mul)

    def run(self, tape, r):
        """Evaluate both ordinary operations and the skip scan on every instruction."""
        cursor = 0

        def read(n):
            nonlocal cursor
            cursor += n
            return tape[cursor-n:cursor]

        def pin(j):
            return self.pack(bit*self.ones for bit in read(self.c)), read(self.m), read(j)

        stack = []
        for j in range(r):
            skip, alt = read(2)
            left, right = pin(j), pin(j)
            x, y = self.fetch(left, stack), self.fetch(right, stack)
            regular = self.arithmetic(x, y, alt)
            stack.insert(0, self.mux(skip, self.skip(left), regular))
        root = self.fetch(pin(r), stack)
        assert cursor == len(tape)
        p = 10*self.s + 11*self.h**2 + 1
        a = 21*self.s + 13*self.h + 1
        assert self.count == r*(p+a+1) + 3*self.c*(r*r + (3*self.m+2)*r + self.m)
        return [*reversed(stack), root]


def check(edges, bags, stats):
    n = max((v for bag in bags for v in bag), default=-1) + 1
    tree = radix.normalize(n, edges, bags, [None] + [0]*(len(bags)-1))
    width = max(1, max(len(x.bag) for x in tree))
    maps = radix.fiber.schedule(tree, width)
    m = len(edges)
    s = max(m.bit_length(), 1) + 8
    graph, tables = static.compile_tree(tree, maps, width, edges, s, stats)
    root, = tables[-1].values()
    tape = assemble(graph, root, m, s)
    bias = 1 << (s-1)
    batch = [[bit for i, flags in enumerate(mask) for bit in
              (flags & 1, 1-(flags >> 1), *gate.wires(s, bias+weights[i]))]
             for mask in product(range(4), repeat=m)
             for weights in ([0]*m, [128, -128, 7, -9])]
    router = Router(s, m, batch)
    cells = router.run(tape, len(graph.blocks))
    expected = [out for _, _, out in graph.blocks] + [root]
    for start in range(0, len(batch), 64):
        chunk = batch[start:start+64]
        values = graph.run(chunk)
        mask = (1 << len(chunk))-1
        for cell, (flag, (w, z)) in zip(cells, expected, strict=True):
            for i, wire in enumerate([flag, *w, *z]):
                assert (cell >> (i*len(batch)+start)) & mask == values[wire]
    stats["tape bits"] += len(tape)
    stats["input bits"] += m*(2+s)
    stats["routed gates"] += router.count
    stats["queries"] += len(batch)
    stats["empty programs"] += not graph.blocks
    stats["block checks"] += len(batch)*len(graph.blocks)
    stats["disabled blocks"] += sum(len(batch)-(x & router.ones).bit_count() for x in cells[:-1])
    stats["absent roots"] += len(batch)-(cells[-1] & router.ones).bit_count()
    stats["live ties"] += router.ties


def main():
    stats = Counter()
    # Probe priority and fallback even on masks the encoder never produces.
    for j in range(9):
        for bits in product(range(2), repeat=j):
            router = Router(4, 0, [[]])
            assert router.route(bits, range(j), 15) == next((i for i, b in enumerate(bits) if b), 15)
            assert router.count == 3*router.c*j
            stats["selector tests"] += 1
    check([], [()], stats)
    pairs = list(combinations(range(3), 2))
    for mask in range(1 << len(pairs)):
        check([e for i, e in enumerate(pairs) if mask >> i & 1], [range(3)], stats)
    check([(0, 1), (0, 2), (0, 3)], [range(4)], stats)
    check([(0, 1), (2, 3)], [(), (0, 1), (2, 3)], stats)
    check([(0, 2), (1, 2), (0, 3), (1, 3)], [(0, 1), (0, 1, 2), (0, 1, 3)], stats)
    assert all(stats[k] for k in ("empty programs", "join emissions", "live ties",
                                  "absent roots", "disabled blocks", "skips", "products"))
    print(stats)


if __name__ == "__main__":
    main()
