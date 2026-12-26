"""Read flat records forward and account for each bank and register pass.

A column stores one bit per simultaneous query. The oracle uses the previous
gate router. Here products and comparisons use ordinary modular arithmetic.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import chain, combinations, combinations_with_replacement, islice, product
from pathlib import Path
from random import Random

spec = spec_from_file_location("assembly", Path(__file__).with_name("urm-assembly-audit.py"))
assembly = module_from_spec(spec)
spec.loader.exec_module(assembly)
radix, gate, routing = assembly.radix, assembly.gate, assembly.routing


def transpose(rows):
    return [gate.value(x) for x in zip(*rows, strict=True)]


class Reader:
    def __init__(self, bits):
        self.source = iter(bits)
        self.reads = 0

    def pull(self, n):
        result = list(islice(self.source, n))
        assert len(result) == n
        self.reads += n
        return result


class Interpreter:
    def __init__(self, m, s, tape, steps, stats):
        self.s, self.m, self.k = s, m, (m+1)**2
        self.c, self.bank_size = 1+s+self.k, (2+s)*m
        self.tape, self.r, self.stats = tape, steps, stats
        self.reads = self.writes = 0

    def costs(self, length):
        r, h, c = self.r, self.bank_size, self.c
        u = r*r + 2*r + (2*r+1)*(c+self.m)
        reads = u + (3*r+1)*h + r*r*c
        writes = (r+1)*c
        assert len(self.tape) == u
        result = (length+1)*reads + length*h, (length+1)*writes + length*h
        slope = (length+1)*(2 + 2*(c+self.m) + 3*h + c)
        fixed = (length+1)*(2*c+self.m+h) + 2*length*h
        assert sum(result) == (length+1)*(1+c)*r*r + slope*r + fixed
        return result

    def sweep(self, data, width, flags, base, offer):
        rows = Reader(data)
        pending = [(bit, rows.pull(width)) for bit in flags]
        assert rows.reads == len(data)
        self.reads += rows.reads
        for bit, x in reversed(pending):
            if bit:
                base = offer(x)
        return base

    def plug(self, bank, stack, pin):
        base, edges, regs = pin
        taken = self.sweep(bank, self.s+2, edges, base, lambda x: x[1:]+base[1+self.s:])
        return self.sweep(stack, self.c, regs, taken, lambda x: x)

    def arithmetic(self, left, right, alt, lanes):
        def unpack(x, i):
            cols = [(v >> i) & 1 for v in x]
            return cols[0], gate.value(cols[1:1+self.s]), gate.value(cols[1+self.s:])

        def cell(i):
            a, w, u = unpack(left, i)
            b, v, z = unpack(right, i)
            # If both are disabled, the final bypass leaves the left data.
            if not alt:
                live, score, mass = a & b, w+v+(1 << (self.s-1)), u*z
            elif not b or (a and w > v):
                live, score, mass = a, w, u
            elif not a or v > w:
                live, score, mass = b, v, z
            else:
                live, score, mass = 1, w, u+z
            return [live, *gate.wires(self.s, score), *gate.wires(self.k, mass)]

        return transpose(cell(i) for i in range(lanes))

    def run(self, bank, lanes, oracle=None):
        start = self.reads, self.writes
        suffix = [1, 0, 1, 1, 0]
        tape = Reader(chain(self.tape, suffix))
        ones = (1 << lanes)-1
        stack = []

        def pin(j):
            return [ones*b for b in tape.pull(self.c)], tape.pull(self.m), tape.pull(j)

        def check(j, bits):
            if oracle is not None:
                assert bits == oracle(j)
                self.stats["outputs" if j == self.r else "registers"] += lanes
            self.writes += len(bits)

        for j in range(self.r):
            skip, alt = tape.pull(2)
            x, y = pin(j), pin(j)
            z = self.arithmetic(self.plug(bank, stack, x), self.plug(bank, stack, y), alt, lanes)
            base, edges, _ = x
            by = self.sweep(bank, self.s+2, edges, base, lambda u: [u[0], *base[1:]])
            by[0] ^= ones
            result = by if skip else z
            check(j, result)
            stack[:0] = result
            assert len(stack) == (j+1)*self.c
        root = self.plug(bank, stack, pin(self.r))
        check(self.r, root)
        assert list(tape.source) == suffix
        self.reads += tape.reads
        reads, writes = self.costs(0)
        assert (self.reads-start[0], self.writes-start[1]) == (reads, writes)
        self.stats["passes"] += 1
        self.stats["reads"] += reads*lanes
        self.stats["writes"] += writes*lanes
        return root

    def compare(self, batch):
        router = routing.Router(self.s, self.m, batch)
        expected = router.run(self.tape, self.r)

        def columns(j):
            live, score, mass = router.unpack(expected[j])
            return [live, *score, *mass]

        self.run(transpose(batch), len(batch), columns)

    def navigate(self, bank, order, target, rank):
        """Actually rebuild each bank and rerun the tape at every position."""
        start = self.reads, self.writes
        root = self.run(bank, 1)
        assert root[0]
        score = root[1:1+self.s]
        q, d, residual, total = [0]*self.m, [1]*self.m, rank, 0
        for j in order:
            source = Reader(bank)
            trial = []
            for i in range(self.m):
                need, allow, *w = source.pull(2+self.s)
                trial.extend((need | q[i], allow & d[i] & (i != j), *w))
            self.reads += source.reads
            self.writes += len(trial)
            y = self.run(trial, 1)
            mass = gate.value(y[1+self.s:])
            width = self.m+1
            count = sum((mass >> (width*i)) & ((1 << width)-1) for i in range(width))
            if not y[0] or y[1:1+self.s] != score:
                count = 0
            take = target[j] if target is not None else residual >= count
            if take:
                if target is None:
                    residual -= count
                else:
                    total += count
                q[j] = 1
            else:
                d[j] = 0
        assert (self.reads-start[0], self.writes-start[1]) == self.costs(len(order))
        assert residual == 0
        self.stats["conditioned calls"] += len(order)
        self.stats["reads"] += self.bank_size*len(order)
        self.stats["writes"] += self.bank_size*len(order)
        return total if target is not None else tuple(q)


def check_guard(n, edges, engine, bank, stats):
    pairs = list(combinations_with_replacement(range(n), 2))
    outside = [e for e in pairs if e not in edges]
    assert len(outside) <= n*n and len(bank) == engine.bank_size
    for mask in product(range(2), repeat=len(outside)):
        required = {e for e, bit in zip(outside, mask, strict=True) if bit}
        required.update(e for i, e in enumerate(edges) if bank[i*(engine.s+2)])
        x = Reader(chain(mask, bank))
        reject = gates = 0
        for bit in x.pull(len(outside)):
            reject |= bit
            gates += 1
        assert x.reads == gates == len(outside)
        assert list(x.source) == bank and bool(reject) == (not required.issubset(edges))
        stats["prefixes"] += 1
        stats["prefix rejections"] += reject
        stats["prefix reads"] += x.reads
        stats["diagonal rejections"] += any(i == j for i, j in required)


def check(edges, bags, stats):
    n = max((v for bag in bags for v in bag), default=-1)+1
    tree = radix.normalize(n, edges, bags, [None]+[0]*(len(bags)-1))
    width = max(1, max(len(x.bag) for x in tree))
    m, s = len(edges), max(1, len(edges).bit_length())+8
    writer = assembly.Writer(edges, s, Counter())
    writer.compile(tree, radix.fiber.schedule(tree, width), width)
    engine = Interpreter(m, s, writer.tape, len(writer.events), stats)
    masks = list(product(product(range(2), repeat=m), repeat=2))
    weights = [[0]*m, [128, -128, 7, -9][:m]]
    batch = [[bit for i in range(m) for bit in
              (req[i], allow[i], *gate.wires(s, (1 << (s-1))+w[i]))]
             for w in weights for req, allow in masks]
    engine.compare(batch)
    for bank in (batch[0], batch[-1]):
        check_guard(n, edges, engine, bank, stats)
    stats["trees"] += 1
    # Small programs exercise actual repeated reads without a solve cache.
    if m > 2:
        return
    family = [tuple(int(e in x) for e in edges) for x in radix.slots.core.matchings(edges)
              if radix.slots.core.unique_matching(edges, x)]
    order = list(range(m)) + ([0] if m else [])
    for bank, (w, (req, allow)) in zip(batch, product(weights, masks), strict=True):
        feasible = {x: sum(a*b for a, b in zip(w, x, strict=True)) for x in family
                    if all(a <= b <= c for a, b, c in zip(req, x, allow, strict=True))}
        opts = sorted(x for x, value in feasible.items() if value == max(feasible.values()))
        for i, x in enumerate(opts):
            assert engine.navigate(bank, order, None, i) == x
            assert engine.navigate(bank, order, x, 0) == i
            stats["round trips"] += 1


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
    assert (stats["trees"], stats["registers"], stats["outputs"]) == (13, 450582, 1052)
    assert stats["conditioned calls"] and stats["round trips"]
    print("Assembled", stats)

    rng, raw = Random(197), Counter()
    for m, s, r in product(range(5), (1, 4, 9), range(10)):
        c = 1+s+(m+1)**2
        u = r*r + 2*r + (2*r+1)*(c+m)
        batch = [rng.choices((0, 1), k=m*(2+s)) for _ in range(8)]
        for tape in ([0]*u, [1]*u, rng.choices((0, 1), k=u)):
            Interpreter(m, s, tape, r, raw).compare(batch)
    print("Arbitrary strings", raw)


if __name__ == "__main__":
    main()
