"""Replay Feed.loadRow in place and from Frame.roundTrip return callbacks."""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path
from random import Random


spec = spec_from_file_location("feed", Path(__file__).with_name("urm-feed-audit.py"))
feed = module_from_spec(spec)
spec.loader.exec_module(feed)
producer, fork, needle = feed.producer, feed.fork, feed.needle
Head, snapshot = feed.Head, feed.snapshot
frame = feed.load("frame")


def head(bits, stale=()):
    h = Head(deque(bits))
    h.free = list(reversed(stale))
    return h


def dimensions(parameter, counts):
    source = snapshot(parameter)
    out, _, paid, _ = fork.run("one", (source, fork.BLANK, fork.BLANK, fork.BLANK),
                               fork.cells(source)+3*len(source[0]), set())
    assert out[0] == source
    slots, digits, cost = frame.depth_marks(list(out[1][0]))
    b = len(source[0])
    assert slots == [1]*b and digits == [1]*(7*b+1).bit_length()
    assert paid == 18*b+3 and paid+cost+4 <= 64*(b*(b*13+3)+1)
    counts["dimensions"] += paid+cost
    return head(slots), head(digits)


def stamp(width, timer):
    source = snapshot(width)
    out, _, paid, _ = fork.run("one", (source, fork.BLANK, fork.BLANK, fork.BLANK),
                               fork.cells(source)+3*len(source[0]), set())
    assert out[0] == source and out[1] == ((1,)*len(source[0]), ())
    paid += feed.rewind(head(*out[1]), timer)
    assert paid == 23*len(source[0])+4
    return paid


def walk(edge, source, width, timer):
    saved, paid = Head(), 0
    while True:
        bit = source.get()
        if bit is None:
            assert not edge
            paid += 1
            break
        if edge and not bit:
            source.put(bit)
            paid += 6
            break
        saved.put(bit)
        paid += 8
        for _ in range(3 if edge else 1):
            paid += stamp(width, timer)
        for _ in range(1 if edge else 2):
            timer.put(1)
            paid += 2
    return paid+feed.rewind(saved, source)


def row_clock(bag, width, tags):
    before = tuple(map(snapshot, (bag, width, tags)))
    timer = Head()
    paid = walk(False, bag, width, timer)
    stop = tags.get()
    assert stop == 0
    paid += 3+walk(True, tags, width, timer)
    tags.put(stop)
    assert tuple(map(snapshot, (bag, width, tags))) == before
    return timer, paid+2


def load_row(bag, width, source, n, m, expected, counts, scratch=()):
    """The dimensions and reference payload are used only by assertions."""
    before, tags, header = snapshot(source), Head(), 0
    for _ in range(2):
        while True:
            bit = source.get()
            assert bit is not None
            tags.put(bit)
            header += 6
            if not bit:
                break
    prefix = tuple(producer.unary(n+1)+producer.unary(m))
    assert snapshot(tags) == (prefix[::-1], ()) and header == 6*len(prefix)
    # Exercise arbitrary stale header cells in the synthetic clock cases.
    tags.free.extend(scratch)
    timer, clock = row_clock(bag, width, tags)
    b, w, size = len(bag.live), len(width.live), len(expected)
    assert snapshot(timer) == ((1,)*size, ())
    assert clock == b*(23*w+21)+m*(69*w+27)+14 <= 64*(size+1)
    heads = [timer, source, tags, Head(), Head(), Head()]
    pc, field = needle.CLOCK, 0
    while pc != needle.STOP:
        pc, work = needle.step(pc, heads)
        field += work
    payload, free = snapshot(heads[5])
    assert payload == tuple(expected) and not free and field == 17*size+2
    assert snapshot(heads[3]) == ((1,)*size, ())
    saved = (prefix+payload)[::-1]
    assert tuple(tags.live) == saved
    assert snapshot(source) == (before[0][len(saved):], saved+before[1])
    # A single turn restores the payload, both delimiters and the marker.
    turn = feed.rewind(tags, source)
    assert turn == 5*len(saved)+1 and snapshot(source) == before
    work = header+clock+field+turn
    assert work <= 86*size+11*(n+m+3)+67
    if n <= 3*b:
        assert work <= 86*size+11*(3*b+m+3)+67
    counts.update(restored=1, payload_bits=size, header_bits=len(prefix), clock=clock, work=work)
    return payload


def synthetic():
    rng, counts = Random(19767), Counter()
    for a, d in product(fork.words(2), repeat=2):
        for (n, m), stale in product(((0, 0), (3, 0), (0, 1), (4, 3)), ((), (0, 1, 0))):
            size = 2*len(a)+m+(len(a)+3*m)*len(d)
            bits = bytes(rng.randrange(2) for _ in range(size))
            tape = producer.unary(n+1)+producer.unary(m)+bits+bytes(stale)
            load_row(head(a, stale), head(d, stale), head(tape, stale),
                     n, m, bits, counts, stale)
    print("Synthetic full rows", counts)


def deliver(b, parameter, rows, sources, counts):
    bag, width = dimensions(parameter, counts)
    recovered = []
    for row, source in zip(rows, sources, strict=True):
        n, m = len(producer.slots.ghosts(row[1])), len(row[1])
        assert max(n, m) <= 3*b
        expected = producer.frames.reference(row)[n+m+2:]
        payload = load_row(bag, width, source, n, m, expected, counts)
        fields, decoded = producer.frames.admission.parse_child(b, m, len(width.live), payload)
        assert decoded == row
        recovered.append(fields)
    counts["groups"] += 1
    if len(recovered) == 2:
        x, y = recovered
        counts["compatible"] += x.active == y.active and not any(
            a and c for a, c in zip(x.covered, y.covered, strict=True))
    return recovered


def round_trip(slots, tape, table, suffix, callback, meter):
    """Input and output are whole packed tables. Only the return pass calls the client."""
    b, stats = len(slots), Counter()

    def turn(source, dst, visit):
        pos = 0
        while source[pos]:
            (n, m, bits, end), copy = frame.reader(slots, source, pos+1, stats, "turn")
            key = producer.frames.tagged(n, m, bits)
            assert key == copy == source[pos+1:end]
            dst = b"\1"+copy+dst
            stats["emit"] += 1+len(copy)
            if visit is not None:
                visit(key)
            pos = end
        return dst, source[pos+1:]

    calls = []

    def returned(key):
        calls.append(key)
        callback(key)

    outward, rest = turn(tape, b"\0", None)
    assert outward == producer.frames.write(b, reversed(table)) and rest == suffix
    one_way = stats["payment"]
    restored, empty = turn(outward, b"\0"+rest, returned)
    assert restored == tape and not empty and slots == [1]*b
    assert calls == [producer.frames.reference(row) for row in reversed(table)]
    assert stats["turn"] == 2*len(table)
    assert stats["payment"] == 2*one_way
    assert stats["emit"] == 2*(len(tape)-len(suffix)-1)
    meter.update(trips=1, empty=not table, invokes=stats["turn"],
                 frame_work=stats["payment"], emit=stats["emit"])
    return restored


def schedule(b, parameter, tables, meter, client=None):
    counts = Counter()
    oracle = iter(product(*(reversed(table) for table in tables)))
    tails = (b"\1\0\0", b"\1\1\0")
    tapes = [bytes(producer.frames.write(b, table))+tails[i] for i, table in enumerate(tables)]
    slots = [[1]*b for _ in tables]
    initial = tapes.copy()
    start = meter["frame_work"]+meter["marker_work"]

    def group(*keys):
        rows = next(oracle)
        assert keys == tuple(map(producer.frames.reference, rows))
        sources = []
        for key in keys:
            source = head(key)
            source.put(1)
            meter["marker_work"] += 2
            sources.append(source)
        before = counts["work"]+counts["dimensions"]
        cached = None
        if client is not None and len(sources) == 2:
            expected = all((r >= 0) == (s >= 0) and not (u and v)
                           for (r, u), (s, v) in zip(rows[0][0], rows[1][0], strict=True))
            cached = feed.pair(b, *(bytes(x.live) for x in sources), expected, meter)
        fields = deliver(b, parameter, rows, sources, counts)
        if client is not None:
            setup = counts["work"]+counts["dimensions"]-before+2*len(sources)
            client(b, rows, fields, cached, setup)

    def outer(key):
        if len(tables) == 1:
            group(key)
        else:
            # Retain the returned tape and the renewed slot stack for the next pass.
            tapes[1] = round_trip(slots[1], tapes[1], tables[1], tails[1],
                                  lambda right: group(key, right), meter)

    tapes[0] = round_trip(slots[0], tapes[0], tables[0], tails[0], outer, meter)
    assert next(oracle, None) is None and tapes == initial
    assert all(s == [1]*b for s in slots)
    # Independent price from the row dimensions. Frame.turn accounts for
    # payment only, so record its existing emit writes separately.
    _, depth, init = frame.depth_marks([1]*b)
    d = len(depth)

    def payment(row):
        n, m = len(producer.slots.ghosts(row[1])), len(row[1])
        w = producer.frames.admission.row_width(b, m, d)
        k = n+m+2+w
        scan = init+5*(n+1)+7*m+5+b*(7*d+8)+1+m*(3*(7*d+1)+5)+1+3*d+1+7*w+1
        return scan+5*k+1+49*k*(k-1)//2+123*k+6+7*b+1

    cost = 2*sum(map(payment, tables[0]))
    inner = 2 if len(tables) == 1 else 2*sum(map(payment, tables[1]))+4*len(tables[1])
    assert meter["frame_work"]+meter["marker_work"]-start == cost+len(tables[0])*inner
    return counts


def empty_sides():
    parameter = head((0,), (1, 0))
    rows = [((producer.slots.OFF,), ()), (((0, 0),), ())]
    meter, counts = Counter(), Counter()
    for tables in ([[]], [rows], [[], []], [[], rows], [rows, []], [rows, rows[::-1]]):
        counts.update(schedule(1, parameter, tables, meter))
    assert meter["trips"] == 10 and meter["empty"] == 5
    assert counts["groups"] == 6 and meter["marker_work"] == 20
    print("Synthetic table schedules", meter, counts)


def replay(tree, b, tables, totals, meters, client=None):
    rows = iter(tables)
    parameter = head(producer.unary(b-1), (1, 0))

    def visit(node):
        op, children = node
        subs = [visit(child) for child in children]
        if op[0] in totals:
            counts = Counter()
            for indices in product(*(range(len(table)) for table in subs)):
                keys, sources = [], []
                for side, (table, i) in enumerate(zip(subs, indices, strict=True)):
                    tape = producer.frames.write(b, table[i:])+bytes([1, side, 0])
                    keys.append(table[i])
                    sources.append(head(tape, (side, 0, 1)))
                deliver(b, parameter, keys, sources, counts)
            scheduled = schedule(b, parameter, subs, meters[op[0]], client)
            assert scheduled == counts
            totals[op[0]].update(scheduled)
            totals[op[0]]["nodes"] += 1
        return next(rows)

    visit(tree)
    assert next(rows, None) is None


def fixtures():
    yield [], [()]
    pairs = list(combinations(range(3), 2))
    for mask in range(1 << len(pairs)):
        yield [e for i, e in enumerate(pairs) if mask >> i & 1], [range(3)]
    yield [(0, 1), (0, 2), (0, 3)], [range(4)]
    yield [(0, 1), (2, 3)], [(), (0, 1), (2, 3)]
    yield [(0, 2), (1, 2), (0, 3), (1, 3)], [(0, 1), (0, 1, 2), (0, 1, 3)]
    yield [(0, 1), (0, 2), (0, 3)], [(0,), (0, 1), (0, 2), (0, 3)]


if __name__ == "__main__":
    synthetic()
    empty_sides()
    totals = {"add": Counter(), "join": Counter()}
    meters = {"add": Counter(), "join": Counter()}
    checked = Counter()
    # Use the producer through table generation. The linker has a separate replay.
    for edges, bags in fixtures():
        q = max((x for bag in bags for x in bag), default=-1)+1
        tree = producer.link.radix.normalize(q, edges, bags, [None]+[0]*(len(bags)-1))
        b = max(1, max(len(node.bag) for node in tree))
        maps = producer.link.radix.fiber.schedule(tree, b)
        m, v, s = len(edges), max(1, q.bit_length()), max(1, len(edges).bit_length())+8
        bits = producer.outline(tree, maps, v, len(tree)-1)+bytes(q*(q+1)//2*(4+s))
        parsed, _, _, rest = producer.read(bits, q, b, v, s, len(tree))
        assert not rest
        tape, tables = producer.produce(parsed, b, v, s, m, Counter())
        replay(parsed, b, tables, totals, meters)
        checked.update(trees=1, nodes=len(tables), description=len(tape))
    assert checked == Counter(trees=13, nodes=129, description=152043)
    assert totals["add"]["groups"] == 140
    assert totals["join"]["groups"] == 215 and totals["join"]["compatible"] == 79
    print("Producer tables", checked)
    for op, counts in totals.items():
        meter = meters[op]
        assert counts["restored"] == counts["groups"]*(2 if op == "join" else 1)
        assert meter["marker_work"] == 2*counts["restored"]
        print(op, "full rows", counts)
        print(op, "round trips", meter)
