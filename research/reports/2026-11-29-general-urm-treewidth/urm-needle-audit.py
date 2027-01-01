"""Replay six-head field reads one pop or push at a time, including stale cells."""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path


spec = spec_from_file_location("raw", Path(__file__).with_name("urm-raw-audit.py"))
raw = module_from_spec(spec)
spec.loader.exec_module(raw)

CLOCK, RENEW, READ, SAVE0, SAVE1, HOLD0, HOLD1, DELIVER, SEND0, SEND1, STOP = range(11)


def step(pc, heads):
    timer, source, saved, renewed, held, ordered = heads
    if pc == CLOCK:
        return (DELIVER, 1) if timer.get() is None else (RENEW, 3)
    if pc == RENEW:
        renewed.put(1)
        return READ, 2
    if pc == READ:
        bit = source.get()
        return (HOLD0, 1) if bit is None else (SAVE0+bit, 3)
    if pc in (SAVE0, SAVE1):
        saved.put(pc-SAVE0)
        return HOLD0+(pc-SAVE0), 2
    if pc in (HOLD0, HOLD1):
        held.put(pc-HOLD0)
        return CLOCK, 2
    if pc == DELIVER:
        bit = held.get()
        return (STOP, 1) if bit is None else (SEND0+bit, 3)
    if pc in (SEND0, SEND1):
        ordered.put(pc-SEND0)
        return DELIVER, 2
    raise AssertionError("no transition out of stop")


def limits(pc, heads):
    t, h = len(heads[0].live), len(heads[4].live)
    if pc == STOP:
        return 0, 0, 0
    if pc >= DELIVER:
        assert not t
        send = int(pc != DELIVER)
        return 2*h+1+send, 5*h+1+2*send, h+send
    return (7*t+2*h+(2, 8, 7, 6, 6, 5, 5)[pc],
            17*t+5*h+(2, 16, 14, 11, 11, 9, 9)[pc],
            4*t+h+(0, 4, 3, 3, 3, 2, 2)[pc])


def size(heads):
    return sum(len(h.live)+len(h.free) for h in heads)


def grouped(heads):
    """Obtain a separate copy of every live and vacated side after the old reader."""
    timer, source, saved, renewed, held, ordered = heads
    assert not (renewed.live or held.live or ordered.live)
    old = raw.Tape(source.live)
    old.saved = saved.live.copy()
    clock, free = timer.live.copy(), [h.free.copy() for h in heads]
    bill = Counter()
    bits, marks = old.field(clock, bill, prefixes=True, free=free)
    return (clock, old.src, old.saved, marks, deque(), bits), free, bill


def replay(heads, stats, controls):
    expected, free, bill = grouped(heads)
    timer, source, saved, renewed, held, ordered = heads
    d, n = len(timer.live), len(source.live)
    read = min(d, n)
    initial = peak = size(heads)
    growth = sum(max(0, length-len(h.free)) for h, length in
                 ((saved, read), (renewed, d), (held, d), (ordered, d)))
    pc, actions, paid = CLOCK, 0, 0
    rank, work, credit = limits(pc, heads)
    while pc != STOP:
        controls.add(pc)
        pc, amount = step(pc, heads)
        actions += 1
        paid += amount
        cells = size(heads)
        r, w, c = limits(pc, heads)
        assert r < rank and w+amount <= work
        assert peak <= cells and cells+c <= peak+credit
        assert actions+r <= 7*d+2 and paid+w <= 17*d+2
        peak, rank, work, credit = cells, r, w, c
    controls.add(pc)
    assert actions == 6*d+read+2 <= 7*d+2
    assert paid == bill["field_work"] == 13*d+4*read+2
    assert peak == initial+growth <= initial+4*d
    assert tuple(h.live for h in heads) == expected and [h.free for h in heads] == free
    stats.update(fields=1, empty=not d, padded=n < d, missing=d-read, work=paid,
                 actions=actions, grouped=bill["steps"], growth=growth)
    stats["max_peak"] = max(stats["max_peak"], peak)


def main():
    stats, controls = Counter(), set()
    for d in range(7):
        clocks = product((0, 1), repeat=d) if d <= 3 else [(1,)*d]
        for timer in clocks:
            for n in range(9):
                for bits in product((0, 1), repeat=n):
                    for stale in (False, True):
                        prior = (0, 1, 0) if stale else ()
                        heads = [raw.Head(deque(xs)) for xs in (timer, bits, prior, (), (), ())]
                        if stale:
                            for i, h in enumerate(heads):
                                h.free = [(k+i) % 2 for k in range(i+1)]
                        outputs = []
                        for _ in range(2):
                            replay(heads, stats, controls)
                            heads[0], heads[3] = heads[3], heads[0]
                            assert heads[0].live == raw.marks(d)
                            while heads[5].live:
                                outputs.append(heads[5].get())
                        assert tuple(outputs) == (bits+(0,)*(2*d))[:2*d]
                        assert tuple(heads[1].live) == bits[2*d:]
                        assert tuple(heads[2].live) == bits[:2*d][::-1]+prior
                        stats.update(pairs=1, stale_pairs=stale)
    assert controls == set(range(11))
    print("Elementary six-head reads", len(controls), "control points", stats)


if __name__ == "__main__":
    main()
