"""Run one requested direction per fresh six-channel delivery.

The named input reader, handoff, delivery checks, arithmetic tapes and raw
interpreter are shared. For long channels the delivery audit streams logical
accesses. Compare the whole answer and every zero-branch probe against direct
enumeration, including restrictions which leave the original optimum unchanged.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations_with_replacement, product
from pathlib import Path


spec = spec_from_file_location("delivery", Path(__file__).with_name("urm-delivery-audit.py"))
delivery = module_from_spec(spec)
spec.loader.exec_module(delivery)
raw = delivery.frame.audit("raw")
ribbon, gate = raw.ribbon, raw.gate
Tapes = ribbon.index.IndexTapes


def stage_masks(a, q, d):
    t = Tapes()
    i, j = t.fork(a)
    u, v = t.fork(q)
    l, r = t.fork(d)
    old, required = t.fork(u)
    yes = t.pair(lambda b, x: x | b, 1, i, v)
    no, allowed = t.fork(t.pair(lambda b, x: x & (1 ^ b), 2, j, r))
    assert not a and not q and not d and t.gates == 3*len(yes)
    return required, allowed, (yes, no, old, l)


def commit_masks(pending, take):
    yes, no, q, d = pending
    out = raw.mix_words(take, yes, q), raw.mix_words(take, d, no)
    assert not any(pending)
    return out


def debit_index(x, y):
    t = Tapes()
    kept, made = t.fork(x)
    delta, take = t.add(made, y, 1, invert=True)
    return t.choose(take, delta, kept), take


def credit_index(take, count, acc):
    return Tapes().add(count, acc, left=take)[0]


def exhaustive():
    z = Counter()
    for m in range(5):
        for a, q, d, bit in product(range(1 << m), range(1 << m), range(1 << m), (0, 1)):
            u, v, pending = stage_masks(*(deque(gate.wires(m, x)) for x in (a, q, d)))
            assert gate.value(u) == q and gate.value(v) == d & ~a
            u.clear()
            v.clear()
            x, y = commit_masks(pending, bit)
            assert gate.value(x) == (q | a if bit else q)
            assert gate.value(y) == (d if bit else d & ~a)
            z.update(masks=1, multi=a.bit_count() > 1)
    for d in range(7):
        for x, y in product(range(1 << d), repeat=2):
            a, b = gate.wires(d, x), gate.wires(d, y)
            word, take = debit_index(deque(a), deque(b))
            assert take == (x >= y) and gate.value(word) == x-take*y
            for bit in (0, 1):
                out = credit_index(bit, deque(a), deque(b))
                assert list(out) == gate.wires(d, bit*x+y)
                z.update(credits=1, wraps=bit*x+y >= 1 << d)
            z.update(debits=1, equal=x == y)
    print("Raw mask and index words", z)


def filter_core(w, k, parts):
    live, score, mass = parts
    t = Tapes()
    a, b = t.fork(score)
    x, y = t.fork(w)
    left, right = t.ge(b, y), t.ge(x, a)
    tally = t.tally(k, mass)
    assert not mass
    enable = live & left & right
    old, result = t.fork(tally, lambda last, bit: bit & enable)
    t.drop(old)
    return result


def cells(*heads):
    return sum(len(h.live)+len(h.free) for h in heads)


def turn(src, dst):
    work = 1
    while (bit := src.get()) is not None:
        dst.put(bit)
        work += 5
    return work


def replay(rows, timer, source, dst, *, stale=False):
    """Batch fields using the same heads, then settle both stacks."""
    saved, fresh, held, ordered, stack = (raw.Head() for _ in range(5))
    pack = timer, source, saved, fresh, held, ordered, stack
    if stale:
        for i, head in enumerate((*pack, dst, rows)):
            head.free.extend([i % 2]*(i+1))
    start, row_space = cells(*pack, dst), cells(rows)
    original, tail = list(source.live), list(dst.live)
    m, width = len(rows.live), len(timer.live)
    work = 0
    # Both zero and one on the row head start a new cycle.
    while rows.get() is not None:
        before, space = work, cells(*pack)
        work += 3
        while timer.get() is not None:
            bit = source.get()
            if bit is None:
                bit = 0
                work += 8
            else:
                saved.put(bit)
                work += 12
            fresh.put(1)
            held.put(bit)
        work += 1
        work += turn(held, ordered)
        work += turn(ordered, stack)
        timer, fresh = fresh, timer
        assert timer.live == raw.marks(width)
        assert not (held.live or ordered.live or fresh.live)
        assert work-before <= 22*width+6 and cells(*pack) <= space+5*width
    work += 1
    work += turn(saved, source)
    work += turn(stack, dst)
    h = m*width
    assert not (rows.live or saved.live or stack.live) and cells(rows) == row_space
    assert cells(*pack, dst) <= start+7*h
    assert list(source.live) == original and list(dst.live) == (original+[0]*h)[:h]+tail
    assert work == 32*h+6*m+3-9*max(0, h-len(original))
    return timer, dst, work


def patch_bits(socket, bank, q, d, totals):
    """Spend the copied force tape as a row timer. Park the bank clock."""
    t = Tapes()
    m, width = len(q), len(socket)
    kept, rows = t.fork(q)
    assert t.extra == 18*m+3
    timer, out, work = replay(raw.Head(rows), raw.Head(socket), raw.Head(bank.src), raw.Head())
    h = len(out.live)
    assert h == m*width and t.extra+work <= 32*h+24*m+6
    assert 32*h+24*m+6+5*h+(3*h+1) <= 64*(h+1)
    # Reuse the returned socket timer, copying the score unchanged.
    stack, fresh = raw.Head(), raw.Head()
    renewal = 0
    while kept:
        for _ in range(2):
            mark = timer.get()
            assert mark == 1
            fresh.put(1)
            renewal += 4
        stack.put(out.get() | kept.popleft())
        stack.put(out.get() & d.popleft())
        while timer.get() is not None:
            fresh.put(1)
            stack.put(out.get())
            renewal += 4
        timer, fresh = fresh, timer
    assert not (d or out.live or fresh.live) and timer.live == raw.marks(width)
    assert renewal == 4*h <= 5*h
    turn(stack, out)
    totals.update(replays=1, bank_reads=h, fork_replay=t.extra+work, bank_reserve=64*(h+1))
    return out.live, timer.live, h


def release(trial, h):
    head = raw.Head(trial.src)
    work = 1
    while head.get() is not None:
        work += 3
    assert work == 3*h+1 and cells(head) == h and not trial.saved


def small_replays():
    z = Counter()
    for m, width, length in product(range(4), range(4), range(7)):
        for word in product((0, 1), repeat=m+length):
            for suffix in ((), (1, 0)):
                rows, src = raw.Head(deque(word[:m])), raw.Head(deque(word[m:]))
                timer, _, work = replay(rows, raw.Head(raw.marks(width)), src,
                                        raw.Head(deque(suffix)), stale=True)
                assert timer.live == raw.marks(width) and work <= m*(32*width+6)+3
                z.update(cases=1, padded=length < m*width, excess=length > m*width,
                         zero_width=not width, no_rows=not m, suffix=bool(suffix))
    print("Physical replay with stale heads", z)
    z = Counter()
    for m, s in product(range(3), (1, 2)):
        h = m*(s+2)
        for length in range(h+1):
            for word in product((0, 1), repeat=length+2*m):
                data, q, d = word[:length], word[length:length+m], word[length+m:]
                bank = raw.Tape(data)
                bits, timer, reads = patch_bits(raw.marks(s+2), bank, deque(q), deque(d), z)
                ref = ribbon.index.changed(s, list(data)+[0]*(h-length), list(q), list(d), Counter())
                assert list(bits) == ref and timer == raw.marks(s+2) and reads == h
                assert tuple(bank.src) == data and not bank.saved
                release(raw.Tape(bits), reads)
                z.update(short=length < h, full=length == h)
    print("Physical bank conditioning", z)


class Supply:
    """A returned kit, restored program and original bank survive each probe."""

    def __init__(self, code, bank, timers, steps, price):
        self.program, self.bank = raw.Tape(code), raw.Tape(bank)
        self.cell, self.edges, self.socket, self.bank_timer = map(deque, timers)
        self.steps, self.paid = deque(steps), price

    def solve(self, bank, totals):
        code, data = list(self.program.src), list(bank.src)
        kit = self.cell, self.edges, self.socket, self.steps
        m, s, r = len(self.edges), len(self.socket)-2, len(self.steps)
        z = Counter()
        trace, suffix, returned = raw.play(self.program, bank, kit, z)
        assert not suffix and not bank.saved and not self.program.saved
        assert list(self.program.src) == code and list(bank.src) == data
        assert returned == tuple(map(raw.marks, (1+s+(m+1)**2, m, s+2, r)))
        self.cell, self.edges, self.socket, self.steps = returned
        oracle = raw.seq.Interpreter(m, s, code, r, Counter())
        assert oracle.run(data, 1, trace.__getitem__) == trace[-1]
        assert (z["reads"], z["writes"], z["cores"]) == (oracle.reads, oracle.writes, r)
        assert z["measured"] == 17*z["reads"]+2*(7*r+3+z["offers"])
        if z["picks"]:
            totals.update(raw.reader_bill(z, m, r))
            totals.update(picks=z["picks"], pick_work=z["pick_work"], offers=z["offers"])
        totals.update(measured=z["measured"], scratch=z["field_work"]-z["measured"])
        self.paid += 64*(z["reads"]+z["writes"]+z["cores"]+2)
        totals.update(solves=1, blocks=r, reads=z["reads"], writes=z["writes"])
        return deque(trace[-1])

    def start(self, selector, totals):
        answer, data = Tapes().fork(self.solve(self.bank, totals))
        self.socket, timer = Tapes().fork(self.socket)
        _, self.objective, _ = raw.parts(timer, data, Counter())
        self.selector = deque(selector)
        return list(answer)

    def probe(self, q, d, totals):
        t = Tapes()
        original = list(self.bank.src)
        expected = ribbon.index.changed(len(self.objective), original, list(q), list(d), Counter())
        patched, self.socket, h = patch_bits(self.socket, self.bank, q, d, totals)
        assert list(patched) == expected and list(self.bank.src) == original
        assert self.bank_timer == raw.marks(h)
        trial = raw.Tape(patched)
        word = self.solve(trial, totals)
        self.socket, timer = t.fork(self.socket)
        self.objective, w = t.fork(self.objective)
        self.selector, k = t.fork(self.selector)
        fields = raw.parts(timer, word, Counter())
        totals.update(probes=1, disabled=not fields[0],
                      lower_score=fields[0] and fields[1] != w)
        result = filter_core(w, k, fields)
        self.paid += 64*(h+1)
        release(trial, h)
        return result


def in_masks(x, q, d):
    return all(a <= b <= c for a, b, c in zip(q, x, d, strict=True))


def fill(timer, dst):
    while timer:
        timer.pop()
        dst.appendleft(0)
    return dst


def walk(src, choices, q, d, rank, value, selected, totals):
    m = len(q)
    choices = deque(choices)
    if rank:
        choices, zeros = Tapes().fork(choices)
        zeros.appendleft(1)
        word = fill(zeros, deque())
    else:
        word = deque(value)
    marker, todo = raw.Tape(), deque()
    while choices:
        choices.pop()
        todo.append(1)
        marker.src.appendleft(0)
    marker.src.appendleft(1)
    target = deque(value if rank else ())
    q, d = deque(q), deque(d)
    i = 0
    while todo:
        todo.pop()
        hot, src.edges = marker.field(src.edges, Counter())
        marker.rewind()
        marker.src.appendleft(0)
        assert list(hot) == [int(j == i) for j in range(m)]
        required, allowed, held = stage_masks(hot, q, d)
        expected = sum(in_masks(x, required, allowed) for x in selected)
        count = src.probe(required, allowed, totals)
        assert gate.value(count) == expected
        if rank:
            take = target.popleft()
            word = credit_index(take, count, word)
        else:
            word, take = debit_index(word, count)
        q, d = commit_masks(held, take)
        i += 1
    assert not target and i == m and src.edges == raw.marks(m)
    assert list(marker.src) == [0]*m+[1]+[0]*m
    Tapes().drop(marker.src)
    assert not marker.src and not marker.saved
    totals.update(rank=rank, unrank=not rank, decisions=i)
    if rank:
        return list(word)
    assert gate.value(word) == 0
    return list(q)


def screen_bits(bs, data, force):
    """Measure the raw words, leaving the full input on its own tape."""
    t = Tapes()
    mask, ms = t.fork(deque(force), lambda last, bit: 1)
    ns, kept, score = ribbon.score_marks(bytearray(bs), ms)
    exponent, edges, choices, timers, widths = ribbon.expand(ns, kept)
    cell, rows, socket, bank = timers
    src, left = t.fork(deque(data), lambda last, bit: 1)
    work = 4*len(mask)+t.extra+score+widths+1
    fresh = bytearray()
    while bank:
        bank.pop()
        left.popleft()
        fresh.append(1)
        work += 7
    bad = 0
    while left:
        left.popleft()
        bad |= src.popleft()
        work += 5
    clocks = cell, rows, socket, fresh
    result = bad, list(src), list(mask), exponent, edges, choices, clocks
    ref, _, _, price = ribbon.inspect(bytearray(bs), force, data)
    assert result == ref and work+1 == price
    return result, work+1


def disabled(ns, cell):
    ns.extend((1, 1))
    clock = deque()
    while ns:
        ns.pop()
        cell.pop()
        clock.append(1)
    clock.popleft()
    out = fill(cell, deque())
    out.appendleft(1)
    return list(fill(clock, out))


def routing_allowance(m, s, c, r, reads, reserve):
    """One allowance per evaluation, including the terminal pin."""
    socket = s+2
    split = (18*socket+3)+4+(17*socket+2)+3*(3*socket+1)+6
    local = 5*split+5*(18*c+3)+6*(12*c+4)+8*(3*c+1)+20
    offers = (3*r+1)*m+r*r
    assert local <= 512*(c+1) and offers <= reads
    overhead = (r+1)*local+3*reads+2*offers
    overhead += 32*reads+9*offers+3*(5*r+2)
    assert overhead <= 9*reserve
    return overhead


def session(channels, rank, value, selected, totals):
    delivery_stats = Counter()
    bs, code, data, q, d, selector = (
        delivery.channel(xs, j >= 3, delivery_stats) for j, xs in enumerate(channels))
    totals.update(channels=delivery_stats["channels"], scanner=delivery_stats["scanner"],
                  delivery=delivery_stats["work"])
    state, setup = screen_bits(bs, data, q)
    bad, bank, mask, ns, ms, choices, timers = state
    m, s, c, h = len(mask), len(ns)+1, len(timers[0]), len(bank)
    assert q == mask and h == m*(s+2) and c == 1+s+(m+1)**2
    if bad:
        z = Counter()
        ribbon.disabled(ns.copy(), timers[0].copy(), s-1, m, z)
        reject = 4+7*(s+1)+1+2+5*(m+1)**2+1+2+5*s+1+20*c+3
        assert z["disabled_work"] == reject and selected is None
        totals.update(rejections=1, paid=setup+reject)
        return disabled(ns, timers[0]), None
    steps, rest, restored, _, _ = ribbon.extent.measure(ns, ms, code)
    assert not rest and list(reversed(restored)) == code
    r = len(steps)
    marker = 7*m+3+m*(24*m+5)+3*(2*m+1)+1
    src = Supply(reversed(restored), bank, timers, steps, setup+marker)
    root = src.start(selector, totals)
    result = walk(src, choices, mask, d, rank, value, selected, totals)
    assert list(src.objective) == root[1:1+s] and list(src.selector) == selector
    assert list(src.program.src) == code and list(src.bank.src) == bank
    reads = len(code)+(3*r+1)*h+r*r*c
    reserve = 64*(reads+(r+1)*c+r+2)
    assert src.paid == setup+marker+reserve+m*(reserve+64*(h+1))
    extra = (m+1)*routing_allowance(m, s, c, r, reads, reserve)
    assert extra <= 9*src.paid
    totals.update(accepted=1, paid=src.paid, additional=extra, empty=not m)
    return root, result


def named(edges, bags, weights, force, permit, size, totals, *, required=(), reject=False):
    """Compile named dense fields with independent input and indexing masks."""
    allocation, link, producer = delivery.allocation, delivery.link, delivery.producer
    m = len(edges)
    q = max((x for bag in bags for x in bag), default=-1)+1
    B = max(0, max(map(abs, weights), default=0)-1).bit_length()
    v, s = max(1, q.bit_length()), B+max(1, m.bit_length())+1
    tree = link.radix.normalize(q, edges, bags, [None]+[0]*(len(bags)-1))
    b, depth = max(1, max(len(node.bag) for node in tree)), len(tree)
    prefix = allocation.named(tree, v, depth-1)
    bias = 1 << (s-1)
    rows = {e: (w, a, d) for e, w, a, d in zip(edges, weights, force, permit, strict=True)}
    dense = bytearray()
    for e in combinations_with_replacement(range(q), 2):
        w, a, d = rows.get(e, (0, 0, 0))
        need = e in required or (reject and e == (0, 0))
        dense.extend((need, 1, *gate.wires(s, bias+w), a, d))
    outline, rest, _ = allocation.translate(prefix+dense, v, b, depth)
    node, pairs, data, tail = producer.read(outline+rest, q, b, v, s, depth)
    assert not tail and rest == dense
    _, guarded, lo, hi = producer.layout.layout(q, pairs, m, s, data, 1, Counter())
    assert lo == force and hi == permit
    tape, _ = producer.produce(node, b, v, s, m, Counter())
    parsed, _, suffix = link.parse(tape, depth, b, v, s, m)
    assert not suffix
    width = (3*depth).bit_length()+producer.layout.attempt_bits(b)
    writer = link.Writer(edges, s, v, width, Counter())
    delivery.handoff.assemble(link, writer, b, producer.normalize_script(parsed, b), Counter())
    selector = [int(size is None or j == size) for j in range(m+1)]
    channels = ribbon.marks(B), writer.tape, guarded, lo, hi, selector
    totals["inputs"] += 1
    if reject:
        answer = [0, *gate.wires(s, bias), *gate.wires((m+1)**2, 0)]
        for rank, value in ((False, [0]*(m+1)), (True, [0]*m)):
            assert session(channels, rank, value, None, totals) == (answer, None)
        return
    core = link.radix.slots.core
    scores = {tuple(int(e in x) for e in edges): sum(rows[e][0] for e in x)
              for x in core.matchings(edges)
              if set(required) <= set(x) and core.unique_matching(edges, x)}
    top = max(scores.values())
    opts = sorted(x for x in scores if scores[x] == top)
    mass = sum(1 << ((m+1)*sum(x)) for x in opts)
    answer = [1, *gate.wires(s, bias+top), *gate.wires((m+1)**2, mass)]
    selected = [x for x in opts if size is None or sum(x) == size]
    chosen = [x for x in selected if in_masks(x, force, permit)]
    assert chosen
    for i, x in enumerate(chosen):
        index = gate.wires(m+1, i)
        assert session(channels, False, index, selected, totals) == (answer, list(x))
        assert session(channels, True, x, selected, totals) == (answer, index)
        totals.update(round_trips=1, negative=top < 0, restricted=len(chosen) < len(opts))


def assembled():
    z = Counter()
    named([], [()], [], [], [], None, z)
    named([], [(0,)], [], [], [], 0, z, reject=True)
    named([(0, 1)], [(0, 1)], [-2], [1], [1], None, z, required=[(0, 1)])
    named([(0, 1)], [(0, 1)], [2], [0], [1], None, z)
    edges, bags = [(0, 1), (2, 3)], [(), (0, 1), (2, 3)]
    named(edges, bags, [0, 0], [0, 0], [1, 1], 1, z)
    named(edges, bags, [0, 0], [1, 0], [1, 1], None, z)
    named(edges, bags, [0, 0], [0, 0], [1, 0], None, z)
    named(edges, bags, [0, 0], [0, 0], [1, 1], None, z, reject=True)
    named([(0, 1), (0, 2), (1, 2)], [range(3)], [3, -4, 3], [0]*3, [1, 0, 1], 1, z)
    assert z["rank"] == z["unrank"] == z["round_trips"]
    assert z["channels"] == 6*(z["accepted"]+z["rejections"])
    assert z["solves"] == z["accepted"]+z["probes"] and z["decisions"] == z["probes"]
    assert z["replays"] == z["probes"] and z["bank_reserve"] == 64*(z["bank_reads"]+z["probes"])
    assert z["negative"] and z["empty"] and z["disabled"] and z["lower_score"]
    print("Named raw sessions with restricted inverse checks", z)


if __name__ == "__main__":
    exhaustive()
    small_replays()
    assembled()
