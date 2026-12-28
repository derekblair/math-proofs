"""Read unary fields and consume selector lists in a forward evaluator.

Check all emitted cells against the integer sequential interpreter. Reuse
the earlier arithmetic, switches, extent recovery and decision routines.
Dimensions are supplied. Counters observe the loops and never time them.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from random import Random


spec = spec_from_file_location("index", Path(__file__).with_name("urm-serial-index-audit.py"))
index = module_from_spec(spec)
spec.loader.exec_module(index)
serial, seq, gate = index.serial, index.seq, index.gate
extent = index.load("extent")


def marks(d):
    return bytearray([1])*d


class Cursor:
    def __init__(self, bits):
        self.src = deque(bits)
        self.saved = []

    def field(self, clock, z):
        fresh, held, word = bytearray(), [], deque()
        reads = 0
        while clock:
            clock.pop()
            fresh.append(1)
            if self.src:
                bit = self.src.popleft()
                self.saved.append(bit)
            else:
                bit = 0
            held.append(bit)
            reads += 1
        while held:
            word.appendleft(held.pop())
        # Test, pop and renew the mark (5), test, pop and save a
        # genuine bit (at most 5), push scratch (2), restore (5).
        z["reads"] += reads
        z["work"] += 17*reads+2
        z["fields"] += 1
        return word, fresh

    def home(self, z):
        work = 1
        while self.saved:
            self.src.appendleft(self.saved.pop())
            work += 5
        z["work"] += work

    def clear(self, z):
        assert not self.saved
        work = 1
        while self.src:
            self.src.popleft()
            work += 3
        z["work"] += work

    def push(self, row, z):
        for bit in reversed(row):
            self.src.appendleft(bit)
            z["writes"] += 1
            z["work"] += 2


def pick(source, timer, selectors, base, offer, z):
    held = 0
    while selectors:
        flag = selectors.popleft()
        row, timer = source.field(timer, z)
        cell = offer(list(row))
        base = serial.forward.mix(flag & (1 ^ held), cell, base, z)
        z["later_hits"] += flag & held
        held |= flag
        # Selector test, pop, lock gates and delivery to ordered row ports.
        z["work"] += 6+2*len(row)
    z["work"] += 1
    source.home(z)
    return base, timer


def fields():
    z = Counter()
    for d, size in product(range(7), range(9)):
        for bits in product((0, 1), repeat=size):
            tape = Cursor(bits)
            first, timer = tape.field(marks(d), z)
            second, timer = tape.field(timer, z)
            assert timer == marks(d)
            assert tuple(first+second) == (bits+(0,)*(2*d))[:2*d]
            assert tuple(tape.src) == bits[2*d:] and tuple(tape.saved) == bits[:2*d]
            tape.home(z)
            assert not tape.saved and tuple(tape.src) == bits
            z.update(words=1, empty=not d, padded=size < 2*d, suffix=size > 2*d)
    print("Adjacent fields including empty timers", z)

    z = Counter()
    for k, d in product(range(4), range(3)):
        for bits in product((0, 1), repeat=k*d+k+d):
            data, flags, initial = bits[:k*d], bits[k*d:k*d+k], list(bits[k*d+k:])
            for raw in (data+(1, 0, 1), data[:len(data)//2]):
                src = Cursor(raw)
                selectors = deque(flags)
                cell, timer = pick(src, marks(d), selectors, initial, list, z)
                assert not selectors and timer == marks(d)
                assert not src.saved and tuple(src.src) == raw
                expected = initial
                if any(flags):
                    i = flags.index(1)*d
                    expected = list((raw+(0,)*(k*d))[i:i+d])
                assert cell == expected
                z.update(cases=1, empty=not k, zero_width=not d, multi=sum(flags) > 1)
    assert z["later_hits"] and z["zero_width"]
    print("Selector lists including repeated hits", z)


class Machine:
    def __init__(self, m, s, steps, code, bank):
        self.m, self.s = m, s
        self.cell, self.socket = marks(1+s+(m+1)**2), marks(s+2)
        self.edges, self.steps = marks(m), steps
        self.program, self.bank = Cursor(code), Cursor(bank)
        self.bank_timer = marks(m*(s+2))

    def evaluate(self, bank, totals):
        program, stack, out = self.program, Cursor([]), Cursor([])
        past, z, trace = bytearray(), Counter(), []
        original, raw, r = list(program.src), list(bank.src), len(self.steps)
        m, s = self.m, self.s
        k, c, b = (m+1)**2, 1+s+(m+1)**2, m*(s+2)

        def read_pin():
            nonlocal past
            base, self.cell = program.field(self.cell, z)
            edges, self.edges = program.field(self.edges, z)
            regs, past = program.field(past, z)
            z["work"] += 2*len(base)
            return list(base), edges, regs

        def plug(base, edges, regs):
            offer = lambda row: row[1:]+base[1+s:]
            cell, self.socket = pick(bank, self.socket, edges, base, offer, z)
            result, self.cell = pick(stack, self.cell, regs, cell, list, z)
            return result

        while self.steps:
            self.steps.pop()
            flags, op_clock = program.field(marks(2), z)
            skip, alt = flags
            z["work"] += 4+4+extent.discard(op_clock)
            left, right = read_pin(), read_pin()
            fork = serial.Tapes()
            edges, saved = fork.fork(left[1])
            assert not left[1] and fork.extra == 18*m+3
            z["work"] += fork.extra
            x, y = plug(left[0], edges, left[2]), plug(*right)
            arith = serial.Tapes()
            prod, best = arith.both(x, y, s, k)
            assert arith.extra == serial.fee(s, k)
            value = serial.forward.mix(alt, best, prod, z)
            base = left[0]
            bypass, self.socket = pick(bank, self.socket, saved, base,
                                       lambda row: [row[0], *base[1:]], z)
            bypass[0] ^= 1
            row = serial.forward.mix(skip, bypass, value, z)
            stack.push(row, z)
            trace.append(row)
            past.append(1)
            z["work"] += 5
        z["work"] += 1
        root = plug(*read_pin())
        out.push(root, z)
        trace.append(list(out.src))
        self.steps = past
        h = r*r+2*r+(2*r+1)*(c+m)
        assert list(program.src) == original[h:]
        program.home(z)
        stack.clear(z)
        assert list(program.src) == original and list(bank.src) == raw
        assert not program.saved and not bank.saved and not stack.src
        assert self.steps == marks(r) and self.edges == marks(m)
        assert self.cell == marks(c) and self.socket == marks(s+2)
        oracle = seq.Interpreter(m, s, (original+[0]*h)[:h], r, Counter())
        assert oracle.run((raw+[0]*b)[:b], 1, trace.__getitem__) == root
        assert z["reads"] == oracle.reads == h+(3*r+1)*b+r*r*c
        assert z["writes"] == oracle.writes == (r+1)*c
        assert z["switches"] == (3*r+1)*m+r*r+2*r
        # Existing serial switch and arithmetic charges remain separate.
        reserve = 64*(z["reads"]+z["writes"]+r+2)
        assert z["work"] <= reserve
        totals.update(z)
        totals.update(solves=1, blocks=r, no_blocks=not r, short_code=len(original) < h,
                      short_bank=len(raw) < b, suffix=len(original) > h, reserve=reserve)
        return root

    def probe(self, q, d, totals):
        raw, z = list(self.bank.src), Counter()
        b = self.m*(self.s+2)
        bits, self.bank_timer = self.bank.field(self.bank_timer, z)
        assert list(bits) == (raw+[0]*b)[:b]
        z["work"] += 2*len(bits)
        trial = Cursor(index.changed(self.s, list(bits), q, d, totals))
        self.bank.home(z)
        assert list(self.bank.src) == raw and self.bank_timer == marks(b)
        result = self.evaluate(trial, totals)
        trial.clear(z)
        assert not trial.src
        reserve = 64*(b+1)
        assert z["work"] <= reserve
        totals.update(bank_work=z["work"], bank_reserve=reserve)
        return result


def arbitrary():
    z, rng = Counter(), Random(60197)
    for m, s, r in product(range(5), (1, 3, 8), range(7)):
        c, b = 1+s+(m+1)**2, m*(s+2)
        h = r*r+2*r+(2*r+1)*(c+m)
        code, bank = rng.choices((0, 1), k=h), rng.choices((0, 1), k=b)
        for tape, raw in (([], []), ([0]*h, [1]*b), ([1]*h, [0]*b),
                          (code+[1, 0, 1], bank+[0, 1]),
                          (code[:rng.randrange(h)], bank[:rng.randrange(b+1)])):
            machine = Machine(m, s, marks(r), tape, raw)
            machine.evaluate(machine.bank, z)
            machine.probe(rng.choices((0, 1), k=m), rng.choices((0, 1), k=m), z)
    assert z["short_code"] and z["short_bank"] and z["later_hits"] and z["suffix"]
    assert z["solves"] == 2*z["banks"]
    print("Arbitrary programs checked at each register", z)


def walks():
    z = Counter()
    for edges, bags, weights, size in (
            ([], [()], [], None),
            ([(0, 1)], [(0, 1)], [0], None),
            ([(0, 1), (2, 3)], [(), (0, 1), (2, 3)], [0, 0], 1),
            ([(0, 1), (0, 2), (1, 2)], [range(3)], [3, -4, 3], None)):
        m, s = len(edges), 5
        n = max((v for bag in bags for v in bag), default=-1)+1
        tree = seq.radix.normalize(n, edges, bags, [None]+[0]*(len(bags)-1))
        width = max(1, max(len(node.bag) for node in tree))
        writer = seq.assembly.Writer(edges, s, Counter())
        writer.compile(tree, seq.radix.fiber.schedule(tree, width), width)
        bias = 1 << (s-1)
        bank = [bit for w in weights for bit in (0, 1, *gate.wires(s, w+bias))]
        scores = {tuple(int(e in x) for e in edges):
                  sum(w for e, w in zip(edges, weights, strict=True) if e in x)
                  for x in seq.radix.slots.core.matchings(edges)
                  if seq.radix.slots.core.unique_matching(edges, x)}
        best = max(scores.values())
        opt = sorted(x for x in scores if scores[x] == best)
        mass = sum(1 << ((m+1)*sum(x)) for x in opt)
        chosen = [x for x in opt if size is None or sum(x) == size]
        selector = [int(size is None or j == size) for j in range(m+1)]

        def session(rank, value):
            choices = bytearray()
            ms, _ = extent.spread(marks(m), choices)
            clock, pending, code, _, _ = extent.measure(marks(s-1), ms, writer.tape)
            assert not pending and clock == marks(len(writer.events))
            machine = Machine(m, s, clock, reversed(code), bank)
            root = machine.evaluate(machine.bank, z)
            assert root == [1, *gate.wires(s, best+bias), *gate.wires((m+1)**2, mass)]

            def probe(q, d):
                y = machine.probe(q, d, z)
                bits = index.checked_scalar(root[1:s+1], selector, y, z)
                assert gate.value(bits) == sum(
                    all(lo <= bit <= hi for lo, bit, hi in zip(q, x, d, strict=True))
                    for x in chosen)
                return bits

            def positions():
                i = 0
                while choices:
                    choices.pop()
                    yield i
                    i += 1

            result = index.walk([0]*m, [1]*m, rank, value, probe, z, positions=positions())
            assert not choices and machine.steps == marks(len(writer.events))
            assert list(machine.program.src) == list(writer.tape)
            assert list(machine.bank.src) == bank
            return result

        assert chosen
        for i, x in enumerate(chosen):
            assert session(False, i) == x and session(True, x) == i
            z["round_trips"] += 1
        z["trees"] += 1
    assert z["walks"] == 2*z["round_trips"]
    assert z["solves"] == z["walks"]+z["probes"] and z["probes"] == z["banks"]
    print("Assembled walks with returned tapes", z)


if __name__ == "__main__":
    fields()
    arbitrary()
    walks()
