"""Check compatibility scratch against the original paired load allowance.

Observe both field walks with the spent first heads parked during the
second. The existing turn, fork, load and interpreter replays check
their own elementary peaks. Keep all inspection scratch during loading.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path

spec = spec_from_file_location("peak", Path(__file__).with_name("urm-peak-audit.py"))
peak = module_from_spec(spec)
spec.loader.exec_module(peak)
slot, head, size, snapshot = peak.slot, peak.head, peak.size, peak.snapshot
producer, needle, fork, feed = peak.producer, peak.needle, peak.fork, peak.load.feed


def route(timer, key, stats, tail=(), stale=()):
    source, tags = head((1, *key, *tail), stale), head(())
    before = snapshot(source)
    base, b = size((source, timer)), len(timer.live)
    for _ in range(2):
        while True:
            bit = source.get()
            assert bit is not None
            tags.put(bit)
            if not bit:
                break
    h = size((tags,))
    assert 3 <= h <= 6*b+3 and size((source, timer, tags)) == base+h
    masks, parked, saved = [], [], head(())
    high = base+h
    for index in range(2):
        heads = [timer, source, saved, head(()), head(()), head(())]
        pc = needle.CLOCK
        while pc != needle.STOP:
            pc, _ = needle.step(pc, heads)
            observed = size((*heads, *parked, tags))
            assert high <= observed <= base+h+4*(index+1)*b
            high = observed
            stats["field_actions"] += 1
        timer = heads[3]
        parked.extend((heads[0], heads[4], heads[5]))
        masks.append(tuple(heads[5].live))
    assert high == base+h+8*b
    assert masks == [tuple(key[h-1+i*b:h-1+(i+1)*b]) for i in range(2)]
    for stack in (saved, tags):
        assert snapshot(source)[1][:len(stack.live)] == tuple(stack.live)
        feed.rewind(stack, source)
        assert size((source, timer, saved, tags, *parked)) == high
    assert snapshot(source) == before and snapshot(timer) == ((1,)*b, ())
    stats.update(routes=1, header_bits=h)
    return timer, masks, high-base


def dimensions(b, stats):
    """Retain all pushes, including spent words on earlier parity passes."""
    before = (tuple(producer.unary(b-1)) if b else (), (0, 1))
    out, _, _, _ = fork.run("one", (before, fork.BLANK, fork.BLANK, fork.BLANK),
                            fork.cells(before)+3*b, set())
    assert out[0] == before and out[1] == ((1,)*b, ())
    marks = list(out[1][0])
    seed, fuel, slots = [0, 1], [1], []
    while marks:
        slots.append(marks.pop())
        seed.extend([1]*7)
        fuel.extend([1]*7)
    start = len(slots)+len(seed)+len(fuel)
    assert start == 15*b+3
    digits, pushes = [], 0
    while seed[-1]:
        assert fuel.pop()
        half, low = [0], 0
        n = len(seed)-1
        while seed.pop():
            low ^= 1
            if not low:
                half.append(1)
        assert not seed and len(half) == n//2+1 and 2+4*(n//2) <= 3*n
        digits.append(1)
        pushes += 1+len(half)
        seed = half
    while fuel:
        assert fuel.pop()
    assert pushes <= 3*(7*b+1)
    assert seed == [0] and (slots, digits) == peak.load.frame.depth_marks([1]*b)[:2]
    amount = sum(map(fork.cells, out[1:]))+start+pushes
    assert amount <= 39*b+6
    stats.update(setups=1, passes=len(digits), depth_pushes=pushes)
    stats["max_dimensions"] = max(amount, stats["max_dimensions"])
    return amount


def check_single(b, key, stats):
    sample = max(dimensions(b, stats)+len(key)+1, peak.observe(key, b, Counter()))
    assert sample <= 7*(producer.frames.keys.key_limit(b)+1)+2*b+4*(7*b+1).bit_length()
    return sample


def check_pair(b, x, y, stats):
    setup = dimensions(b, stats)+len(x)+len(y)+2
    width = ((1,)*b, ())
    out, _, _, _ = fork.run("one", (width, fork.BLANK, fork.BLANK, fork.BLANK), 4*b, set())
    assert out[0] == width
    timer, (a, u), left = route(head(*out[1]), x, stats)
    timer, (c, v), right = route(timer, y, stats)
    assert snapshot(timer) == width
    ok, _ = feed.emit.replay(a, c, u, v, stats)
    assert ok == (a == c and not any(l and r for l, r in zip(u, v, strict=True)))
    extra = sum(map(fork.cells, out[1:]))+left+right+17*b
    k, w = producer.frames.keys.key_limit(b), (7*b+1).bit_length()
    limit = 7*(k+1)+2*b+4*w
    amounts = []
    for key, scratch in ((x, left), (y, right)):
        loaded = peak.observe(key, b, Counter())
        minimum = b+w+1+len(key)
        charged = max(minimum, loaded)+scratch+10*b
        assert charged <= limit
        if len(key) == k:
            assert charged+9 == limit
            stats["saturated_rows"] += 1
        amounts.append(loaded)
    sample = max(setup, max(b+w+len(x)+len(y)+2, sum(amounts))+1+extra)
    assert sample <= 2*limit+1
    stats["max_pair"] = max(sample, stats["max_pair"])
    stats["max_extra"] = max(extra, stats["max_extra"])
    return sample


def synthetic():
    stats = Counter()
    for b in range(9):
        w = (7*b+1).bit_length()
        rows = []
        for n, m in product((0, 3*b), repeat=2):
            payload = bytes((i+n+m) % 2 for i in range(b*(2+w)+m*(1+3*w)))
            key = producer.frames.tagged(n, m, payload)
            rows.append(key)
            route(head([1]*b, (1, 0)), key, stats, (1, 1, 0), (0, 1, 0))
        for x, y in product(rows, repeat=2):
            check_pair(b, x, y, stats)
    assert stats["circuits"] == 144 and stats["saturated_rows"] == 96
    print("Synthetic compatibility and load cuts", stats)


def main():
    synthetic()
    stats, frames = Counter(), Counter()
    for bits, tag, _, _, parsed, tables in slot.supplied(Counter(), Counter()):
        b, r, rows = len(tag.live), len(slot.TAIL), iter(tables)
        k, w = producer.frames.keys.key_limit(b), (7*b+1).bit_length()
        limit = 7*(k+1)+2*b+4*w
        states = (4*b+2)**(15*b+2)
        table = 2+states*(k+1)+2*b+k*k+14*k
        lengths = [len(producer.frames.write(b, t))+r for t in tables]
        reserve = len(tables)*(1+states*(k+1)+r)
        assert sum(lengths) <= reserve
        active = 3*b

        def visit(node):
            nonlocal active
            op, children = node
            subs = [visit(child) for child in children]
            if op[0] == "add":
                cut = peak.trip(b, subs[0], slot.TAIL, 0,
                                lambda x: check_single(b, x, stats), frames)
                active = max(active, 2*b+cut)
            elif op[0] == "join":
                left, right = subs
                lo, hi = (len(producer.frames.write(b, t))+r for t in subs)

                def nested(x):
                    return peak.trip(b, right, slot.TAIL, 0,
                                     lambda y: check_pair(b, x, y, stats), frames)

                cut = peak.trip(b, left, slot.TAIL, b+hi, nested, frames)
                assert cut <= lo+hi+2*(1+2*b+k*k+14*k+limit)+1
                active = max(active, b+cut)
            return next(rows)

        visit(parsed)
        assert next(rows, None) is None
        source = len(bits)+2
        sample = sum(lengths)+max(source+4*b, source+b+active)
        assert sample <= source+reserve+4*b+2*(r+table+limit)+1
        stats["max_sample"] = max(sample, stats["max_sample"])
        stats["trees"] += 1
    assert stats["trees"] == 13 and stats["circuits"] == 215 and stats["setups"] == 355
    assert 0 < stats["accepted"] < stats["circuits"]
    assert frames["trips"] == 69 and frames["frame_calls"] == 752
    print("Producer compatibility and load cuts", stats, frames)


if __name__ == "__main__":
    main()
