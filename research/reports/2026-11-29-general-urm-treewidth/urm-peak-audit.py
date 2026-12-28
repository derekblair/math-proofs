"""Count live frame tapes, transfer interfaces and elementary load heads.

Replay the same producer tables and serial primitives as the Feed tests.
Check both the dimension allowance and a stronger bound using the actual
table lengths, even on empty inner scans. This is a selected-space test.
"""
from collections import Counter
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

spec = spec_from_file_location("load", Path(__file__).with_name("urm-feed-load-audit.py"))
load = module_from_spec(spec)
spec.loader.exec_module(load)
producer, frame, needle, fork = load.producer, load.frame, load.needle, load.fork
head, snapshot, size = load.head, load.snapshot, needle.size


@cache
def interfaces(key):
    """Re-create both encoded tracks and run the memory tape scanner."""
    n = len(key)
    code = b"".join(b"\1"*i + bytes((0, mode, mode & bit))
                    for mode in (1, 0) for i, bit in enumerate(key))
    blank = bytes(n)
    memory, answers, _ = frame.execute(blank, code)
    first, second, _ = frame.transfer(key)
    assert first == bytes(memory) == key == second == bytes(answers[n:])
    assert bytes(answers[:n]) == blank
    cursor = bytes([1])*n
    amount = sum(map(len, (key[::-1], key, cursor, code, blank, memory, answers, first, second)))
    assert amount == n*n+14*n
    return amount


def observe(key, b, stats, tail=(), stale=()):
    """Read the two tags and retain their stack into the six-head reader."""
    width = (7*b+1).bit_length()
    bag, digit = head([1]*b, stale), head([1]*width, stale)
    source, tags = head((1, *key, *tail), stale), head(())
    state = snapshot(source)
    base = size((source, bag, digit))
    tags_peak = base
    for _ in range(2):
        while True:
            bit = source.get()
            assert bit is not None
            tags.put(bit)
            tags_peak = max(tags_peak, size((source, tags, bag, digit)))
            if not bit:
                break
    h = len(tags.live)
    w = len(key)+1-h
    assert tags_peak == base+h
    cap = base+2*h+b+3*width+5*w
    timer = head(())
    before = tuple(map(snapshot, (bag, digit, tags)))
    # Each fork checks its elementary peak and exact final occupancy
    # internally. Include all parked heads and prior timer marks.
    for edge, walk in enumerate((bag, tags)):
        if edge:
            assert tags.get() == 0
        saved = head(())
        while True:
            bit = walk.get()
            if bit is None or (edge and not bit):
                if edge:
                    assert bit == 0
                    walk.put(bit)
                break
            saved.put(bit)
            for _ in range(3 if edge else 1):
                load.stamp(digit, timer)
                parked = size((bag, digit, source, tags, saved, timer))+edge*b
                assert parked+3*width <= cap
                stats["stamps"] += 1
            for _ in range(1 if edge else 2):
                timer.put(1)
        assert len(walk.free) >= len(saved.live)
        load.feed.rewind(saved, walk)
        if edge:
            tags.put(0)
    assert tuple(map(snapshot, (bag, digit, tags))) == before
    assert snapshot(timer) == ((1,)*w, ())
    heads = (timer, source, tags, head(()), head(()), head(()))
    parked = size((bag, digit))+b+h+3*width
    pc, peak = needle.CLOCK, 0
    while True:
        at = size(heads)+parked
        assert peak <= at <= cap
        peak = at
        if pc == needle.STOP:
            break
        pc, _ = needle.step(pc, heads)
        stats["field_actions"] += 1
    assert peak == cap
    assert snapshot(heads[5]) == (tuple(key[h-1:]), ())
    assert snapshot(source)[1] == tuple(tags.live)+state[1]
    load.feed.rewind(tags, source)
    assert snapshot(source) == state
    stats.update(reads=1, header=h, payload=w)
    return peak+w


def trip(b, table, tail, park, client, stats):
    slots, tape = [1]*b, bytes(producer.frames.write(b, table))+tail
    peak = 0

    def turn(src, dst, back):
        nonlocal peak
        pos = 0
        while src[pos]:
            live = len(src)-pos+len(dst)
            assert live == len(tape)+1
            (_, _, _, end), key = frame.reader(slots, src, pos+1, Counter(), "turn")
            assert slots == [1]*b and key == src[pos+1:end]
            dst = b"\1"+key+dst
            assert len(src)-end+len(dst) == live
            extra = client(key) if back else park
            peak = max(peak, live+2*b+interfaces(key)+extra)
            stats["frame_calls"] += 1
            pos = end
        peak = max(peak, b+len(src)-pos+len(dst)+park)
        return dst, src[pos+1:]

    out, rest = turn(tape, b"\0", False)
    assert rest == tail
    assert turn(out, b"\0"+rest, True) == (tape, b"")
    stats["trips"] += 1
    return peak


def check(b, tables, stats, tails=(b"\1\0\0", b"\1\1\0\1")):
    k, w = producer.frames.keys.key_limit(b), (7*b+1).bit_length()
    q = 7*(k+1)+2*b+4*w
    lengths = [len(producer.frames.write(b, t))+len(s) for t, s in zip(tables, tails)]
    count = (4*b+2)**(15*b+2)
    for t, n, s in zip(tables, lengths, tails):
        assert len(t) <= count and n <= 1+len(s)+len(t)*(k+1)

    def group(*keys):
        heads = [observe(key, b, stats) for key in keys]
        assert max(heads) <= q
        stats["pairs" if len(keys) == 2 else "singles"] += 1
        return sum(heads)+len(keys)-1

    client, park = group, 0
    if len(tables) == 2:
        park = b+lengths[1]

        def client(key):
            return trip(b, tables[1], tails[1], 0, lambda y: group(key, y), stats)

    a = head(producer.unary(b-1), (0, 1))
    peak = size((a,))+trip(b, tables[0], tails[0], park, client, stats)
    limit = size((a,))+sum(n+1+2*b+k*k+14*k+q for n in lengths)+len(tables)-1
    assert peak <= limit
    stats["schedules"] += 1
    stats["max_selected"] = max(peak, stats["max_selected"])
    return peak-2  # fresh tag in the tree replay, no stale tag cells


def main():
    small, stats, retained = Counter(), Counter(), Counter()
    row = [((producer.slots.OFF,), ())]
    for tables in ([[]], [row], [[], []], [row, []], [[], row], [row, row]):
        check(1, tables, small)
    for b in range(6):
        w = (7*b+1).bit_length()
        for n, m in ((0, 0), (3*b, 0), (0, 3*b), (3*b, 3*b)):
            body = bytes(i % 2 for i in range(b*(2+w)+m*(1+3*w)))
            observe(producer.frames.tagged(n, m, body), b, small, (1, 1), (0, 1, 0))
    print("Synthetic cuts", small)
    for edges, bags in load.fixtures():
        q = max((x for bag in bags for x in bag), default=-1)+1
        tree = producer.link.radix.normalize(q, edges, bags, [None]+[0]*(len(bags)-1))
        b = max(1, max(len(node.bag) for node in tree))
        maps = producer.link.radix.fiber.schedule(tree, b)
        v, s = max(1, q.bit_length()), max(1, len(edges).bit_length())+8
        bits = producer.outline(tree, maps, v, len(tree)-1)+bytes(q*(q+1)//2*(4+s))
        parsed, _, _, rest = producer.read(bits, q, b, v, s, len(tree))
        assert not rest
        _, tables = producer.produce(parsed, b, v, s, len(edges), Counter())
        rows = iter(tables)
        active = 3*b
        tail = b"\1\1\0\1"
        r = len(tail)
        k = producer.frames.keys.key_limit(b)
        states = (4*b+2)**(15*b+2)
        table_limit = 2+states*(k+1)+2*b+k*k+14*k
        load_limit = 7*(k+1)+2*b+4*(7*b+1).bit_length()
        resident = sum(len(producer.frames.write(b, t))+r for t in tables)
        allowance = len(tables)*(1+states*(k+1)+r)
        assert resident <= allowance

        def visit(node):
            nonlocal active
            op, children = node
            subs = [visit(child) for child in children]
            if op[0] in ("add", "join"):
                peak = check(b, subs, stats, (tail, tail))
                active = max(active, peak+(b if len(subs) == 1 else 0))
            return next(rows)

        visit(parsed)
        assert next(rows, None) is None
        stats["trees"] += 1
        source = len(bits)+2  # old suffix and two stale input cells
        observed = resident+max(source+4*b, source+b+active)
        assert observed <= source+allowance+4*b+2*(r+table_limit+load_limit)+1
        retained.update(tables=len(tables), packed_and_tails=resident)
        retained["max_sample"] = max(retained["max_sample"], observed)
    assert stats["trees"] == 13 and stats["trips"] == 69 and stats["frame_calls"] == 752
    assert stats["singles"] == 140 and stats["pairs"] == 215 and stats["reads"] == 570
    print("Producer frame and load cuts", stats)
    print("Tree cuts with all supplied tables retained", retained)


if __name__ == "__main__":
    main()
