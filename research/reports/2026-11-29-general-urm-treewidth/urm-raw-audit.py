"""Replay the raw-word evaluator against the integer sequential interpreter.

Each field starts with six independent heads. The three returned live
words and renewed timer pass to the caller. Only program and file slots
enter the old read count. Score splits use separate scratch reads.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from random import Random


spec = spec_from_file_location("ribbon", Path(__file__).with_name("urm-ribbon-audit.py"))
ribbon = module_from_spec(spec)
spec.loader.exec_module(ribbon)
serial, seq, gate = ribbon.serial, ribbon.seq, ribbon.gate


def marks(d):
    return deque([1]*d)


class Head:
    """Keep vacated cells on the free side until overwritten."""

    def __init__(self, live=None):
        self.live = deque() if live is None else live
        self.free = []

    def get(self):
        if self.live:
            bit = self.live.popleft()
            self.free.append(bit)
            return bit
        return None

    def put(self, bit):
        if self.free:
            self.free.pop()
        self.live.appendleft(bit)


class Tape:
    def __init__(self, bits=()):
        self.src = deque(bits)
        self.saved = deque()

    def field(self, timer, z, *, scratch=False, prefixes=False, free=None):
        clock, source, saved = Head(timer), Head(self.src), Head(self.saved)
        fresh, held, ordered = Head(), Head(), Head()
        width, available, prior = len(timer), len(self.src), len(self.saved)
        work = steps = 0
        heads = clock, source, saved, fresh, held, ordered
        capacity = prior+available+5*width
        if free is not None:
            for head, stale in zip(heads, free, strict=True):
                head.free = stale
                capacity += len(stale)
            z["reused"] += 1

        def check(delivering):
            footprint = sum(len(h.live)+len(h.free) for h in heads)
            left, pending = len(clock.live), len(held.live)
            assert footprint+4*left+pending <= capacity
            assert steps+2*left+pending+2-delivering == 2*width+2
            assert work+17*left+5*pending+2-delivering <= 17*width+2
            z["prefixes"] += 1

        while True:
            if prefixes:
                check(False)
            steps += 1
            if clock.get() is None:
                work += 1
                break
            bit = source.get()
            if bit is None:
                work += 8
                bit = 0
            else:
                work += 12
                saved.put(bit)
            fresh.put(1)
            held.put(bit)
        while True:
            if prefixes:
                check(True)
            steps += 1
            bit = held.get()
            if bit is None:
                work += 1
                break
            ordered.put(bit)
            work += 5
        actual = min(width, available)
        assert not clock.live and not held.live
        assert len(ordered.live) == len(fresh.live) == width and len(saved.live) == prior+actual
        if free is None:
            assert len(clock.free) == len(held.free) == width and len(source.free) == actual
        else:
            assert sum(len(h.live)+len(h.free) for h in heads) <= capacity
        assert steps == 2*width+2 and work == 13*width+4*actual+2 <= 17*width+2
        z["scratch_reads" if scratch else "reads"] += width
        z["spindles"] += 1
        z["steps"] += steps
        z["field_work"] += work
        if not scratch:
            z["measured"] += work
            z["missing"] += width-actual
        z["padded_bits"] += width-actual
        return ordered.live, fresh.live

    def rewind(self):
        while self.saved:
            self.src.appendleft(self.saved.popleft())

    def push(self, word, z):
        assert not self.saved
        z["writes"] += len(word)
        prepend(word, self.src)


def prepend(word, dst):
    held = []
    while word:
        held.append(word.popleft())
    while held:
        dst.appendleft(held.pop())
    return dst


def select(src, timer, selectors, z):
    """Latch one complete word and continue reading through all later rows."""
    hit = None
    while selectors:
        flag = selectors.popleft()
        row, timer = src.field(timer, z)
        z["offers"] += 1
        if flag and hit is None:
            hit = row
        elif flag:
            z["later_hits"] += 1
    src.rewind()
    return hit, timer


def parts(socket, word, z):
    socket.popleft()
    socket.popleft()
    flag = word.popleft()
    tail = Tape(word)
    score, _ = tail.field(socket, z, scratch=True)
    return flag, score, tail.src


def pack(flag, score, coeff):
    return prepend(deque([flag]), prepend(score, coeff))


def operate(left, right, z):
    l, w, x = left
    r, v, y = right
    s, k = len(w), len(x)
    t = serial.Tapes()
    ps, bs, a, b = t.scores(l, r, w, v)
    pc, bc = t.residues(l, r, a, b, x, y)
    assert t.gates+2 == 31*s+11*k*k+13*k+2
    assert t.extra+8 == 252*s+43+60*k*k+147*k+24+8
    z["cores"] += 1
    return pack(l & r, ps, pc), pack(l | r, bs, bc)


def mix_words(flag, x, y):
    return serial.Tapes().choose(flag, x, y)


def play(program, bank, kit, z):
    """Consume the step tape and return the past marks as its replacement."""
    cell, edges, socket, steps = kit
    past, stack, trace = deque(), Tape(), []
    fork = serial.Tapes().fork

    def pin():
        nonlocal cell, edges, past
        base, cell = program.field(cell, z)
        flags, edges = program.field(edges, z)
        regs, past = program.field(past, z)
        return base, flags, regs

    def lookup(base, flags, regs):
        nonlocal cell, socket
        socket, copy = fork(socket)
        offer, socket = select(bank, socket, flags, z)
        if offer is not None:
            offer.popleft()
            base = prepend(offer, parts(copy, base, z)[2])
            z["edge_updates"] += 1
        hit, cell = select(stack, cell, regs, z)
        if hit is not None:
            z["overrides"] += 1
            return hit
        return base

    while steps:
        steps.popleft()
        flags, _ = program.field(marks(2), z)
        skip, alt = flags
        (base, mask, regs), right = pin(), pin()
        base, saved = fork(base)
        mask, again = fork(mask)
        x, y = lookup(base, mask, regs), lookup(*right)
        socket, l = fork(socket)
        socket, r = fork(socket)
        prod, best = operate(parts(l, x, z), parts(r, y, z), z)
        value = mix_words(alt, best, prod)
        bypass, socket = select(bank, socket, again, z)
        live = saved.popleft()
        if bypass is not None:
            live = bypass.popleft()
        saved.appendleft(live ^ 1)
        row = mix_words(skip, saved, value)
        trace.append(list(row))
        stack.push(row, z)
        past.append(1)
    out = Tape()
    out.push(lookup(*pin()), z)
    trace.append(list(out.src))
    suffix = list(program.src)
    program.rewind()
    while stack.src:
        stack.src.popleft()
    assert not stack.saved and not stack.src
    return trace, suffix, (cell, edges, socket, past)


def reader_bill(z, m, r):
    """Count program fields once and charge each physical pick in full."""
    assert z["picks"] == 5*r+2 and z["offers"] == (3*r+1)*m+r*r
    assert z["pick_fields"] <= z["measured"]
    amount = z["measured"]-z["pick_fields"]+z["pick_work"]
    limit = 32*z["reads"]+9*z["offers"]+29*r+12
    assert amount <= limit <= 64*(z["reads"]+z["writes"]+r+2)
    return Counter(reader_work=amount, reader_limit=limit)


def evaluate(m, s, r, code, raw, totals, kit=None):
    c, b = 1+s+(m+1)**2, m*(s+2)
    h = r*r+2*r+(2*r+1)*(c+m)
    program, bank, z = Tape(code), Tape(raw), Counter()
    widths = c, m, s+2, r
    if kit is None:
        kit = tuple(map(marks, widths))
    trace, rest, returned = play(program, bank, kit, z)
    assert rest == code[h:] and returned == tuple(map(marks, widths))
    assert not program.saved and not bank.saved
    assert list(program.src) == code and list(bank.src) == raw
    ref = seq.Interpreter(m, s, (code+[0]*h)[:h], r, Counter())
    assert ref.run((raw+[0]*b)[:b], 1, trace.__getitem__) == trace[-1]
    assert z["reads"] == ref.reads == h+(3*r+1)*b+r*r*c
    assert z["writes"] == ref.writes == (r+1)*c
    assert z["offers"] == (3*r+1)*m+r*r
    assert z["cores"] == r and len(trace) == r+1
    splits = 2*r+z["edge_updates"]
    assert z["scratch_reads"] == splits*s
    assert z["spindles"] == 7*r+3+z["offers"]+splits
    slots = z["reads"]+z["scratch_reads"]
    assert z["steps"] == 2*(slots+z["spindles"])
    assert z["field_work"] == 17*slots+2*z["spindles"]-4*z["padded_bits"]
    field_cap = 17*z["reads"]+2*(7*r+3+z["offers"])
    assert z["measured"]+4*z["missing"] == field_cap
    assert field_cap <= 64*(z["reads"]+z["writes"]+r+2)
    if z["picks"]:
        totals.update(reader_bill(z, m, r))
    totals.update(z)
    totals.update(solves=1, empty=not r, short_code=len(code) < h,
                  short_bank=len(raw) < b, suffix=len(code) > h)
    return trace[-1]


def fields():
    z = Counter()
    for width, size in product(range(7), range(9)):
        for bits in product((0, 1), repeat=size):
            src = Tape(bits)
            # Stale bits may occur under any head. Exchange the consumed
            # timer with its renewal before reading the adjacent field.
            free = [[i % 2]*(i+1) for i in range(6)]
            first, timer = src.field(marks(width), z, prefixes=True, free=free)
            free[0], free[3] = free[3], free[0]
            second, timer = src.field(timer, z, prefixes=True, free=free)
            assert timer == marks(width)
            assert tuple(first+second) == (bits+(0,)*(2*width))[:2*width]
            assert tuple(src.src) == bits[2*width:]
            assert tuple(src.saved) == bits[:2*width][::-1]
            src.rewind()
            assert tuple(src.src) == bits and not src.saved
            z.update(cases=1, empty=not width, padded=size < 2*width)
    assert z["steps"] == z["prefixes"]
    print("Paired six-head fields", z)
    z = Counter()
    for k, width in product(range(4), range(4)):
        for bits in product((0, 1), repeat=k*(width+1)):
            data, flags = bits[:k*width], bits[k*width:]
            for raw in (data+(1, 0), data[:len(data)//2]):
                src = Tape(raw)
                hit, timer = select(src, marks(width), deque(flags), z)
                assert timer == marks(width) and tuple(src.src) == raw and not src.saved
                if any(flags):
                    start = flags.index(1)*width
                    assert tuple(hit) == (raw+(0,)*(k*width))[start:start+width]
                else:
                    assert hit is None
                z.update(cases=1, multi=sum(flags) > 1, zero_width=not width)
    assert z["multi"] and z["later_hits"] and z["zero_width"]
    print("Raw first-hit words", z)


def arbitrary():
    z, rng = Counter(), Random(61197)
    for m, s, r in product(range(5), (1, 3, 8), range(7)):
        c, b = 1+s+(m+1)**2, m*(s+2)
        h = r*r+2*r+(2*r+1)*(c+m)
        code, bank = rng.choices((0, 1), k=h), rng.choices((0, 1), k=b)
        for tape, raw in (([], []), ([0]*h, [1]*b), ([1]*h, [0]*b), (code, bank),
                          (code+[1, 0, 1], bank+[0, 1]),
                          (code[:rng.randrange(h)], bank[:rng.randrange(b+1)])):
            evaluate(m, s, r, tape, raw, z)
    assert all(z[key] for key in ("short_code", "short_bank", "suffix", "empty",
                                  "overrides", "later_hits", "edge_updates"))
    print("Arbitrary raw programs", z)


def assembled():
    z = Counter()
    for edges, bags in (([], [()]), ([(0, 1)], [(0, 1)]),
                        ([(0, 1), (2, 3)], [(), (0, 1), (2, 3)]),
                        ([(0, 1), (0, 2), (1, 2)], [range(3)])):
        m, s = len(edges), 5
        n = max((v for bag in bags for v in bag), default=-1)+1
        tree = seq.radix.normalize(n, edges, bags, [None]+[0]*(len(bags)-1))
        width = max(1, max(len(node.bag) for node in tree))
        writer = seq.assembly.Writer(edges, s, Counter())
        writer.compile(tree, seq.radix.fiber.schedule(tree, width), width)
        family = [x for x in seq.radix.slots.core.matchings(edges)
                  if seq.radix.slots.core.unique_matching(edges, x)]
        for weights in ([0]*m, [3, -4, 3][:m]):
            bias = 1 << (s-1)
            bank = [bit for w in weights for bit in (0, 1, *gate.wires(s, bias+w))]
            bound = s-1-max(1, m.bit_length())
            guard = [0]*(n*(n+1)//2-m)
            bad, data, _, ns, ms, _, timers = ribbon.setup(bound, [0]*m, guard, bank, Counter())
            steps, pending, code, _, _ = ribbon.extent.measure(ns, ms, writer.tape)
            assert not bad and data == bank and not pending
            assert list(reversed(code)) == list(writer.tape)
            kit = tuple(map(deque, (*timers[:3], steps)))
            root = evaluate(m, s, len(writer.events), list(reversed(code)), data, z, kit)
            scores = [sum(w for e, w in zip(edges, weights, strict=True) if e in x) for x in family]
            top = max(scores)
            mass = sum(1 << ((m+1)*len(x)) for x, w in zip(family, scores, strict=True)
                       if w == top)
            assert root == [1, *gate.wires(s, bias+top), *gate.wires((m+1)**2, mass)]
        z["trees"] += 1
    print("Assembled raw optima and histograms", z)


if __name__ == "__main__":
    fields()
    arbitrary()
    assembled()
