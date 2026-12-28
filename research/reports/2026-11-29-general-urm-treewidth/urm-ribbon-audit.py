"""Read unary fields and consume selector lists in a forward evaluator.

For the assembled walks, start with the unary weight exponent, force
mask and guarded input. Check all emitted cells against the integer
sequential interpreter. Reuse the earlier arithmetic, switches, extent
recovery and decision routines. Counters never time the loops.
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


def split(xs):
    second = bytearray()
    first, cost = extent.spread(xs, second)
    return first, second, cost


def score_marks(bs, ms):
    """Keep one edge count and use the other for unary halving."""
    src, kept, work = split(ms)
    work += 3
    if not src:
        bs.append(1)
        return bs, kept, work
    fuel, source, fee = split(src)
    word = bytearray([0])
    work += fee
    while source:
        word.append(source.pop())
        work += 5
    work += 1
    while fuel and word[-1]:
        fuel.pop()
        half, parity = bytearray([0]), 0
        while word.pop():
            work += 3
            parity ^= 1
            if not parity:
                half.append(1)
                work += 2
        bs.append(1)
        word = half
        work += 3+10
    assert word == bytearray([0])
    return bs, kept, work+3+extent.discard(fuel)


def tile(outer, width, dest):
    work = 1
    while outer:
        outer.pop()
        width, fee = extent.spread(width, dest)
        work += 3+fee
    return width, dest, work


def expand(ns, ms):
    exponent, y, work = split(ns)
    cell, socket, fee = split(y)
    work += fee
    copies = []
    for _ in range(5):
        kept, ms, fee = split(ms)
        copies.append(kept)
        work += fee
    recover, decisions, edges, outer, width = copies
    outer.append(1)
    width.append(1)
    cell.extend((1, 1))
    width, cell, fee = tile(outer, width, cell)
    work += 8+fee+extent.discard(width)
    socket.extend((1, 1, 1))
    socket, bank, fee = tile(ms, socket, bytearray())
    return exponent, recover, decisions, (cell, edges, socket, bank), work+6+fee


def inspect(bs, force, data):
    """Cancel the bank against a copy of input length before testing the guard."""
    tape = serial.Tapes()
    mask, ms = tape.fork(tape.supply(force), lambda last, bit: 1)
    restored = tape.deliver(mask)
    ns, kept, score = score_marks(bs, ms)
    exponent, recover, decisions, timers, widths = expand(ns, kept)
    cell, edges, socket, bank = timers
    src, left = tape.fork(deque(data), lambda last, bit: 1)
    renew = bytearray()
    work = tape.extra+score+widths+1
    while bank:
        bank.pop()
        left.pop()
        renew.append(1)
        work += 7
    bad = 0
    while left:
        left.pop()
        bad |= src.popleft()
        work += 5
    clocks = (cell, edges, socket, renew)
    return (bad, list(src), restored, exponent, recover, decisions, clocks), score, widths, work+1


def disabled(ns, cell, n, m, z):
    """Emit the inactive bit, biased zero and the empty histogram."""
    ns.extend((1, 1))
    clock, out, work = bytearray(), deque(), 4
    while ns:
        ns.pop()
        cell.pop()
        clock.append(1)
        work += 7
    clock.pop()
    work += 3
    for timer in (cell, clock):
        if timer is clock:
            out.appendleft(1)
            work += 2
        while timer:
            timer.pop()
            out.appendleft(0)
            work += 5
        work += 1
    t = serial.Tapes()
    first, second = t.fork(out)
    x = t.deliver(first)
    assert x == list(second) == [0, *gate.wires(n+1, 1 << n), *gate.wires((m+1)**2, 0)]
    c = n+2+(m+1)**2
    work += t.extra
    assert work == 4+(7*(n+2)+1)+2+(5*(m+1)**2+1)+2+(5*(n+1)+1)+20*c+3
    assert work <= 36*c
    z.update(disabled_work=work, disabled_limit=36*c, disabled_cells=1)


def setup(B, force, guard, bank, z):
    result, score, widths, work = inspect(marks(B), force, guard+bank)
    bad, raw, mask, ns, ms, choices, timers = result
    m, g = len(force), len(guard)
    d = m.bit_length()
    n = B+max(1, d)
    c, h = n+2+(m+1)**2, m*(n+3)
    assert len(bank) == h and h <= c*c
    assert bad == any(guard) and raw == bank and mask == force
    assert ns == marks(n) and ms == choices == marks(m)
    assert timers == (marks(c), marks(m), marks(n+3), marks(h))
    passes = sum(3*((m >> i)+1)+2*(m >> (i+1))+10 for i in range(d))
    assert score == (19*m+6+passes+3*(m-d)+4 if m else 4)
    assert score <= 5*m*m+35*m+10
    expected = (14*n+2+35*m+5+8+(m+1)*(7*(m+1)+4)+1+3*(m+1)+1
                +6+m*(7*(n+3)+4)+1)
    assert widths == expected <= 64*c+7*h
    expected = 4*m+18*m+3+score+widths+18*(g+h)+3+7*h+1+5*g+1
    limit = 128*c+32*h+23*g+18
    assert work == expected <= limit
    z.update(setups=1, zero_edges=not m, empty_guard=not g, guard_reads=g,
             rejected=bad, accepted=not bad, setup_work=work, setup_limit=limit)
    if bad:
        disabled(ns, timers[0], n, m, z)
    return result


def boundaries():
    rng, z = Random(601970), Counter()
    counts = sorted({(1 << i)+offset for i in range(8) for offset in (-1, 0, 1)})
    guards = [list(bits) for g in range(4) for bits in product((0, 1), repeat=g)]
    guards.extend(([0]*17, [1]+[0]*16, [0]*16+[1]))
    for B, m, guard in product((0, 1, 4, 17, 64), counts, guards):
        force = rng.choices((0, 1), k=m)
        bank = rng.choices((0, 1), k=m*(B+max(1, m.bit_length())+3))
        setup(B, force, guard, bank, z)
    assert z["zero_edges"] and z["empty_guard"] and z["accepted"] and z["rejected"]
    print("Recovered widths and guard boundaries", z)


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
        ordered, held = deque(row), []
        work = 2*len(row)
        while ordered:
            held.append(ordered.popleft())
            z["writes"] += 1
            work += 5
        while held:
            self.src.appendleft(held.pop())
            work += 5
        assert work+2 == 12*len(row)+2
        z["work"] += work+2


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


def patch(bits, socket, q, d, z):
    """Pop the two flag marks and use the rest to time the score copy."""
    need, permit, rev = deque(q), deque(d), []
    while need:
        socket.pop()
        socket.pop()
        rev.append(bits.popleft() | need.popleft())
        rev.append(bits.popleft() & permit.popleft())
        renewed = bytearray([1, 1])
        z["work"] += 8
        while socket:
            socket.pop()
            renewed.append(1)
            rev.append(bits.popleft())
            z["work"] += 4
        socket = renewed
    assert not bits and not permit
    out = deque()
    while rev:
        out.appendleft(rev.pop())
    return out, socket


def relay_cases():
    z = Counter()
    for s, m in product((1, 2, 3), range(3)):
        width = s+2
        h = m*width
        for row in product((0, 1), repeat=h+2*m):
            q, d = row[h:h+m], row[h+m:]
            raw = list(row[:h])
            before = z["work"]
            out, timer = patch(deque(raw), marks(width), q, d, z)
            assert timer == marks(width) and z["work"] == before+4*h
            assert list(out) == index.changed(s, raw, q, d, z)
    print("Conditioning with renewed socket timers", z)


class Machine:
    def __init__(self, m, s, steps, code, bank, timers):
        self.m, self.s = m, s
        self.cell, self.edges, self.socket, self.bank_timer = timers
        self.steps = steps
        self.program, self.bank = Cursor(code), Cursor(bank)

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

        def boundary():
            j = len(past)
            used = (len(program.src)+len(program.saved)+len(stack.src)+len(bank.src)
                    +len(self.socket)+len(self.cell)+len(self.edges)+j
                    +len(self.steps)+len(self.bank_timer))
            assert j+len(self.steps) == r and not stack.saved and not bank.saved
            assert used == len(original)+j*c+len(raw)+s+2+c+m+r+b
            if len(original) == r*r+2*r+(2*r+1)*(c+m) and len(raw) == b:
                assert used <= 4*len(original)+2*b
                z["full_boundaries"] += 1
            z["boundaries"] += 1

        boundary()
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
            boundary()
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
        o = (3*r+1)*m+r*r
        assert z["switches"] == o+2*r and z["fields"] == 7*r+3+o
        # Existing serial switch and arithmetic charges remain separate.
        a, w = z["reads"], z["writes"]
        budget = (17*a+2*(7*r+3+o)+2*a+6*o+(5*r+2)+(5*a+(5*r+3))
                  +11*r+(18*r*m+3*r)+(5*r+1)+(12*w+2*(r+1))+(3*w+1))
        reserve = 64*(a+w+r+2)
        assert z["work"] <= budget <= reserve
        totals.update(z)
        totals.update(solves=1, blocks=r, no_blocks=not r, short_code=len(original) < h,
                      short_bank=len(raw) < b, suffix=len(original) > h,
                      budget=budget, reserve=reserve)
        return root

    def probe(self, q, d, totals):
        raw, z = list(self.bank.src), Counter()
        b = self.m*(self.s+2)
        bits, self.bank_timer = self.bank.field(self.bank_timer, z)
        assert list(bits) == (raw+[0]*b)[:b]
        z["work"] += 2*len(bits)
        expected = index.changed(self.s, list(bits), q, d, totals)
        conditioned, self.socket = patch(bits, self.socket, q, d, z)
        assert self.socket == marks(self.s+2) and list(conditioned) == expected
        trial = Cursor(conditioned)
        self.bank.home(z)
        assert list(self.bank.src) == raw and self.bank_timer == marks(b)
        result = self.evaluate(trial, totals)
        trial.clear(z)
        assert not trial.src
        reserve = 64*(b+1)
        assert z["work"] <= 17*b+2+2*b+(5*b+1)+(3*b+1)+5*b <= reserve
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
            timers = marks(c), marks(m), marks(s+2), marks(b)
            machine = Machine(m, s, marks(r), tape, raw, timers)
            machine.evaluate(machine.bank, z)
            machine.probe(rng.choices((0, 1), k=m), rng.choices((0, 1), k=m), z)
    assert z["short_code"] and z["short_bank"] and z["later_hits"] and z["suffix"]
    assert z["solves"] == 2*z["banks"]
    print("Arbitrary programs checked at each register", z)


def walk(machine, choices, mask, allowed, rank, value, probe, totals):
    m, todo, marker = len(mask), bytearray(), Cursor([])
    z = Counter(work=3)
    while choices:
        choices.pop()
        todo.append(1)
        marker.src.appendleft(0)
        z["work"] += 7
    marker.src.appendleft(1)
    target = deque(value if rank else ())
    word = gate.wires(m+1, 0 if rank else value)
    while todo:
        todo.pop()
        flags, machine.edges = marker.field(machine.edges, z)
        marker.home(z)
        marker.src.appendleft(0)
        z["work"] += 2*len(flags)+2
        i = z["positions"]
        assert list(flags) == [int(j == i) for j in range(m)]
        ops = index.IndexTapes()
        need, permit, held = ops.prepare(list(flags), mask, allowed)
        count = probe(need, permit)
        word, _, mask, allowed = ops.decide(
            held, target.popleft() if rank else None, count, word)
        z["positions"] += 1
    assert not target and z["positions"] == m and machine.edges == marks(m)
    assert list(marker.src) == [0]*m+[1]+[0]*m
    marker.clear(z)
    assert z["work"] == 7*m+3+m*(24*m+5)+3*(2*m+1)+1
    assert z["work"] <= 24*(1+machine.s+(m+1)**2)
    totals.update(walks=1, marker_work=z["work"], decisions=m)
    return gate.value(word) if rank else tuple(mask)


def walks():
    z = Counter()
    for edges, bags, weights, size in (
            ([], [()], [], None),
            ([(0, 1)], [(0, 1)], [0], None),
            ([(0, 1), (2, 3)], [(), (0, 1), (2, 3)], [0, 0], 1),
            ([(0, 1), (0, 2), (1, 2)], [range(3)], [3, -4, 3], None)):
        m, s = len(edges), 5
        n = max((v for bag in bags for v in bag), default=-1)+1
        bound = s-1-max(1, m.bit_length())
        assert all(abs(w) <= 1 << bound for w in weights)
        g = n*(n+1)//2-m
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

        def session(rank, value, guard):
            before = z["reserve"]+z["bank_reserve"]
            bad, raw, mask, ns, ms, choices, timers = setup(bound, [0]*m, guard, bank, z)
            if bad:
                return None
            clock, pending, code, _, recovery = extent.measure(ns, ms, writer.tape)
            assert not pending and clock == marks(len(writer.events))
            assert recovery <= 39*len(writer.tape)+3
            z["recovery"] += recovery
            machine = Machine(m, s, clock, reversed(code), raw, timers)
            root = machine.evaluate(machine.bank, z)
            assert root == [1, *gate.wires(s, best+bias), *gate.wires((m+1)**2, mass)]

            def probe(q, d):
                y = machine.probe(q, d, z)
                bits = index.checked_scalar(root[1:s+1], selector, y, z)
                assert gate.value(bits) == sum(
                    all(lo <= bit <= hi for lo, bit, hi in zip(q, x, d, strict=True))
                    for x in chosen)
                return bits

            result = walk(machine, choices, mask, [1]*m, rank, value, probe, z)
            assert not choices and machine.steps == marks(len(writer.events))
            assert list(machine.program.src) == list(writer.tape)
            assert list(machine.bank.src) == bank
            r, c, h = len(writer.events), 1+s+(m+1)**2, len(bank)
            reads = len(writer.tape)+(3*r+1)*h+r*r*c
            writes, offers = (r+1)*c, (3*r+1)*m+r*r
            reserve = 64*(reads+writes+r+2)
            charge = z["reserve"]+z["bank_reserve"]-before
            old_fee = 7*reads+writes+2*r*c+5*offers+(offers+2*r)*(18*c+4)
            assert charge == reserve+m*(reserve+64*(h+1))
            assert charge <= 128*((m+1)*(old_fee+(r+2))+10*m*h)
            return result

        assert chosen
        if g:
            before = z["recovery"], z["solves"]
            assert session(False, 0, [1]+[0]*(g-1)) is None
            assert before == (z["recovery"], z["solves"])
        for i, x in enumerate(chosen):
            assert session(False, i, [0]*g) == x and session(True, x, [0]*g) == i
            z["round_trips"] += 1
        z["trees"] += 1
    assert z["rejected"] and z["accepted"] == z["walks"] == 2*z["round_trips"]
    assert z["solves"] == z["walks"]+z["probes"] and z["probes"] == z["banks"]
    print("Assembled walks with returned tapes", z)


if __name__ == "__main__":
    boundaries()
    fields()
    relay_cases()
    arbitrary()
    walks()
