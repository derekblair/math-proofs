"""Keep both seven-head files across a whole evaluation.

Reuse the raw arithmetic, program reader and index walks. Check each physical
capture against the first selected slice, and each solve against the sequential
interpreter. The meter covers file access and control, excluding arithmetic,
score splits and the observation of an unread program suffix.
"""
from collections import Counter, deque
from functools import partial
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from unittest.mock import patch


spec = spec_from_file_location("pick", Path(__file__).with_name("urm-spindle-pick-audit.py"))
pick = module_from_spec(spec)
spec.loader.exec_module(pick)
raw, index, turn, cells = pick.raw, pick.index, pick.turn, pick.cells
Head = raw.Head
session = index.session


class Pack:
    """Only the two timer roles swap. Keep all vacated cells between calls."""

    def __init__(self, timer, source):
        self.clock, self.source = Head(timer), Head(source)
        self.saved, self.fresh, self.held, self.ordered, self.stack = (Head() for _ in range(5))
        self.heads = (self.clock, self.source, self.saved, self.fresh,
                      self.held, self.ordered, self.stack)
        for i, head in enumerate(self.heads):
            head.free.extend([i % 2]*(i+1))
        self.work = self.calls = 0

    def capture(self, selectors, z):
        rows, dst = Head(selectors), Head()
        clock, fresh = self.clock, self.fresh
        src, saved, held, ordered, stack = self.source, self.saved, self.held, self.ordered, self.stack
        d, k = len(clock.live), len(selectors)
        original = tuple(src.live)
        first = selectors.index(1) if 1 in selectors else None
        assert clock.live == raw.marks(d)
        assert not (saved.live or fresh.live or held.live or ordered.live or stack.live)
        start, work, locked = cells(*self.heads), 0, False
        fields = 0
        while (flag := rows.get()) is not None:
            before = work
            work += 6
            field = 1
            while clock.get() is not None:
                bit = src.get()
                if bit is None:
                    bit = 0
                    field += 8
                else:
                    saved.put(bit)
                    field += 12
                fresh.put(1)
                held.put(bit)
            field += turn(held, ordered)
            fields += field
            work += field
            if flag and not locked:
                work += turn(ordered, stack)
                locked = True
            else:
                work += pick.drain(ordered)
                z["later_hits"] += flag
            clock, fresh = fresh, clock
            assert not (fresh.live or held.live or ordered.live)
            assert len(clock.live) == d and len(stack.live) == locked*d
            assert work-before <= 22*d+9
        work += 1+turn(saved, src)+turn(stack, dst)
        self.clock, self.fresh = clock, fresh
        self.work += work
        self.calls += 1
        slots = k*d
        missing = max(0, slots-len(original))
        assert tuple(src.live) == original and not (saved.live or stack.live)
        assert cells(rows) == k and cells(*self.heads, dst) <= start+7*slots
        assert locked == (first is not None)
        if locked:
            assert tuple(dst.live) == (original+(0,)*missing)[first*d:(first+1)*d]
        else:
            assert not dst.live
        assert fields == 17*slots+2*k-4*missing
        assert work == 25*slots+7*d*locked+9*k+3-9*missing <= k*(32*d+9)+3
        z.update(picks=1, offers=k, hits=locked, hit_empty=locked and not d,
                 pick_work=work, pick_fields=fields, measured=fields, field_work=fields,
                 reads=slots, missing=missing, padded_bits=missing,
                 spindles=k, steps=2*(slots+k), repeat_picks=self.calls > 1)
        return dst.live if locked else None


def write(word, scratch, dst, z):
    """Two turns preserve the row order and every older bit."""
    assert not scratch.live
    expected = tuple(word)+tuple(dst.live)
    source, width = Head(word), len(word)
    start = cells(source, scratch, dst)
    fee = turn(source, scratch)+turn(scratch, dst)
    assert not (source.live or scratch.live) and tuple(dst.live) == expected
    assert fee == 10*width+2 and cells(source, scratch, dst) <= start+2*width
    z.update(writes=width, push_work=fee)


def small():
    z = Counter()
    for d, k in product(range(4), range(4)):
        for bits in product((0, 1), repeat=k*(d+1)):
            file = Pack(raw.marks(d), deque())
            data, flags = bits[:k*d], bits[k*d:]
            for j in range(k):
                write(deque(data[j*d:(j+1)*d]), file.stack, file.source, z)
            for mask in (flags, flags[::-1]):
                out = file.capture(deque(mask), z)
                if any(mask):
                    offset = (k-1-mask.index(1))*d
                    assert tuple(out) == data[offset:offset+d]
                else:
                    assert out is None
            assert pick.drain(file.source) == 3*k*d+1
            z.update(cases=1, multi=sum(flags) > 1, empty=not k)
    assert z["hit_empty"] and z["later_hits"] and z["multi"]
    print("Repeated register captures with stale cells", z)


def play(program, bank, kit, z, *, report=None):
    cell, edges, socket, steps = kit
    c, m, d, r = map(len, kit)
    timers = raw.serial.Tapes()
    cell, cell_scan = timers.fork(cell)
    socket, socket_scan = timers.fork(socket)
    assert timers.extra == 18*(c+d)+6
    registers, sockets = Pack(cell_scan, deque()), Pack(socket_scan, bank.src)
    heads = registers.heads+sockets.heads
    initial = cells(*heads)
    source, saved = Head(program.src), Head(program.saved)
    future, past, trace = Head(steps), Head(), []
    fork = raw.serial.Tapes().fork

    def field(timer):
        return program.field(timer, z, free=([], source.free, saved.free, [], [], []))

    def pin():
        nonlocal cell, edges, past
        base, cell = field(cell)
        flags, edges = field(edges)
        regs, renewed = field(past.live)
        past = Head(renewed)
        return base, flags, regs

    def lookup(base, flags, regs):
        nonlocal socket
        socket, copy = fork(socket)
        offer = sockets.capture(flags, z)
        if offer is not None:
            offer.popleft()
            base = raw.prepend(offer, raw.parts(copy, base, z)[2])
            z["edge_updates"] += 1
        assert len(registers.source.live) == len(regs)*c
        hit = registers.capture(regs, z)
        if hit is not None:
            z["overrides"] += 1
            return hit
        return base

    ticks = 1
    while future.get() is not None:
        j = len(trace)
        assert cells(*heads) <= initial+7*(3*j*m*d+j*(j-1)*c)+2*j*c
        (skip, alt), _ = field(raw.marks(2))
        (base, mask, regs), right = pin(), pin()
        base, seed = fork(base)
        mask, again = fork(mask)
        x, y = lookup(base, mask, regs), lookup(*right)
        socket, left_clock = fork(socket)
        socket, right_clock = fork(socket)
        prod, best = raw.operate(raw.parts(left_clock, x, z), raw.parts(right_clock, y, z), z)
        value = raw.mix_words(alt, best, prod)
        bypass = sockets.capture(again, z)
        live = seed.popleft()
        if bypass is not None:
            live = bypass.popleft()
        seed.appendleft(live ^ 1)
        row = raw.mix_words(skip, seed, value)
        trace.append(list(row))
        write(row, registers.stack, registers.source, z)
        past.put(1)
        ticks += 5
    out = Head()
    assert cells(*heads) <= initial+7*(3*r*m*d+r*(r-1)*c)+2*r*c
    write(lookup(*pin()), registers.stack, out, z)
    assert cells(*heads, out) <= initial+7*((3*r+1)*m*d+r*r*c)+2*(r+1)*c
    trace.append(list(out.live))
    suffix, consumed = list(source.live), len(saved.live)
    rewind = turn(saved, source)
    release = pick.drain(registers.source)
    assert not (registers.source.live or program.saved or bank.saved)
    assert registers.clock.live == cell and sockets.clock.live == socket
    assert registers.calls == 2*r+1 and sockets.calls == 3*r+1
    assert registers.work+sockets.work == z["pick_work"]
    assert ticks == 5*r+1 and rewind == 5*consumed+1 and release == 3*r*c+1
    assert z["push_work"] == (10*c+2)*(r+1)
    readers = raw.reader_bill(z, m, r)
    used = readers["reader_work"]+timers.extra+z["push_work"]+ticks+rewind+release
    limit = (readers["reader_limit"]+timers.extra+(10*c+2)*(r+1)
             +5*r+1+5*z["reads"]+1+3*r*c+1)
    reserve = 64*(z["reads"]+z["writes"]+r+2)
    assert used <= limit <= reserve
    z.update(file_work=used, file_limit=limit, file_reserve=reserve, timer_forks=timers.extra,
             tick_work=ticks, rewind_work=rewind, release_work=release)
    if report is not None:
        report.update({key: z[key] for key in ("file_work", "file_limit", "file_reserve", "timer_forks",
                      "tick_work", "rewind_work", "release_work", "push_work", "repeat_picks")})
    return trace, suffix, (cell, edges, socket, past.live)


def checked_session(channels, rank, value, selected, totals):
    """Check the sum separately on each query, including guard failures."""
    z = Counter()
    with patch.object(raw, "play", partial(play, report=z)):
        result = session(channels, rank, value, selected, z)
    bank = z["fork_replay"]+8*z["bank_reads"]+z["replays"]
    used = z["file_work"]+bank
    assert used <= z["file_reserve"]+z["bank_reserve"] <= z["paid"]
    bs, _, data, force, _, _ = channels
    state, _, _, setup = raw.ribbon.inspect(bs.copy(), force, data)
    bad, _, _, ns, _, _, timers = state
    m = len(force)
    assert bad == z["rejections"]
    if z["rejections"]:
        assert not (used or z["solves"] or z["probes"])
        raw.ribbon.disabled(ns, timers[0], len(ns), m, z)
    else:
        assert z["solves"] == 1+z["probes"] and z["probes"] == z["replays"]
        z["marker_work"] = 7*m+3+m*(24*m+5)+3*(2*m+1)+1
    control = setup+z["marker_work"]+z["disabled_work"]
    assert control+used <= control+z["file_reserve"]+z["bank_reserve"] == z["paid"]
    totals.update(z)
    totals.update(file_bank=used, bank_work=bank, setup_work=setup, session_work=control+used)
    return result


if __name__ == "__main__":
    small()
    with patch.object(raw, "play", play):
        raw.arbitrary()
        raw.assembled()
    with patch.object(index, "session", checked_session):
        index.assembled()
