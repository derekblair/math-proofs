"""One producer traversal from unary-prefixed named inputs, with no table oracle.

Decode the actual deposited bits, run the aligned filter or matching guard,
feed trials, seal the action frames, and build the next packed tape from
the raw stack. Only after the run compare every table and the archive
against the older array-order producer. Shared Python circuit, framing,
codec, compression and normalization routines are not independent proofs.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from unittest.mock import patch


def load(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(f"urm-{name}-audit.py"))
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


align, spool, wire = map(load, ("align", "spool", "wire"))
trial, slot, code = spool.trial, align.slot, align.code
prod, frame = spool.producer, slot.loads.frame
table, gate, tag = prod.frames, prod.gate, prod.unary


def recover(b, key):
    n, m, bits, end = table.raw_row(b, key, 0, Counter())
    assert end == len(key)
    _, row = code.parse_child(b, m, (7*b+1).bit_length(), bits)
    assert table.reference(row) == key and len(prod.slots.ghosts(row[1])) == n
    return row


def filtered(b, param, keys, rows, stats):
    """Drive the writer's pop loop with the stack made by align.check."""
    d = (7*b+1).bit_length()
    sources = [slot.head(k) for k in keys]
    for h in sources:
        h.put(1)
    stats["marker_work"] += 2*len(keys)
    cached = None
    if len(keys) == 2:
        expected = all((r >= 0) == (s >= 0) and not (u and v)
                       for (r, u), (s, v) in zip(rows[0][0], rows[1][0], strict=True))
        check = slot.feed.emit.replay

        def capture(*args):
            nonlocal cached
            out = check(*args)
            cached = out[0]
            return out

        with patch.object(slot.feed.emit, "replay", capture):
            slot.inspect(param, *(bytes(h.live) for h in sources), expected, stats)
        assert cached == expected
    bag, width = slot.loads.dimensions(param, stats)
    measured, cols = [], []
    for row, k, src in zip(rows, keys, sources, strict=True):
        n, m = len(prod.slots.ghosts(row[1])), len(row[1])
        word = slot.loads.load_row(bag, width, src, n, m, k[n+m+2:], stats)
        measured.append(align.measure(b, d, word))
        parsed, child = code.parse_child(b, m, d, word)
        assert child == row
        cols.append(parsed)
    mask, cost = align.enable(measured[0][2], sum(v[1] for v in measured)+int(len(keys) == 1))
    fee = cost+sum(v[3] for v in measured)
    circuit, fetch = code.test_words, code.fetch_record
    stack, pending, group = deque([0]), [], Counter()

    def grab(layout, w, tape, counts, kind):
        item = fetch(layout, w, tape, counts, kind)
        if kind == "raw" and item is not None:
            assert not pending
            pending.append(item[0][1:])
        return item

    def screen(w, layout, children, packet, counts):
        assert d == w and mask == layout
        expected = circuit(w, layout, children, packet, counts)
        return align.check(b, d, measured, cached, pending.pop(), cols, expected, group, stack)

    with patch.object(code, "test_words", screen), patch.object(code, "fetch_record", grab):
        reference, charge = code.stream_codes(rows[0], rows[1] if len(rows) == 2 else None, Counter())
    assert not pending
    stats.update(groups=1, proposals=group["visits"], passed=group["admitted"],
                 filters=fee+charge+group["alignment"]+group["handoff"]+group["tests"])

    def pop():
        packets = code.pop_passing(mask, d, bytearray(reversed(stack)), Counter(), suffix=b"")
        for words, want in zip(packets, reference, strict=True):
            pins = tuple(code.value(w) for w, on in zip(words, mask, strict=True) if on)
            assert pins == want
            stats["popped"] += 1
            yield pins

    return pop(), charge


def guarded(b, op, k, stats, source=None):
    """Replace trial decisions by those read on the deposited payload."""
    n, m, bits, end = table.raw_row(b, k, 0, Counter())
    assert end == len(k)
    w, x = (7*b+1).bit_length(), op[1]
    if source is None:
        field = deque(tag(x) if op[0] == "drop" else tag(x)+tag(op[2]))
        extra = 0
    else:
        field, extra = source()
    if op[0] == "drop":
        kept, (active, allowed, covered), fee = wire.run(b, m, w, deque(bits), field, None)
        assert not field and fee+extra <= 89*len(bits)+30
        assert bytes(kept) == bits
        stats.update(guard=fee, drops=1)
        original = trial.matching.drop_guard

        def drop(g, a, c):
            assert allowed == original(g, a, c)
            assert not active[x] and not covered[x]
            return allowed

        return patch.object(trial.matching, "drop_guard", drop)
    l, r, work = wire.fork(field)
    assert not field
    answers, kept = {}, deque(bits)
    for take, index in ((1, l), (0, r)):
        kept, answers[take], fee = wire.run(b, m, w, kept, index, take)
        work += fee
        assert bytes(kept) == bits and not index
    assert work+extra <= 252*len(bits)+108
    stats.update(guard=work, edges=1)
    original = trial.matching.edge_guard

    def edge(g, a, c, i, j, take, d, u, v):
        same, live, ok, next_mask = original(g, a, c, i, j, take, d, u, v)
        active, allowed, result = answers[take]
        assert (live, ok, tuple(next_mask)) == (active, allowed, result)
        return same, active, allowed, list(result)

    return patch.object(trial.matching, "edge_guard", edge)


def collect(b, clock, pile, stats):
    """Use the shared frame reader for the raw pop and each probe."""
    probe = table.probe_record

    def inspect(b, tape, pos, held, query, counts):
        if not tape[pos]:
            return probe(b, tape, pos, held, query, counts)
        (_, _, _, end), copy = frame.reader(clock, tape, pos+1, stats, "probes")
        expected = bytes(query)
        result = probe(b, tape, pos, held, query, counts)
        assert result == (int(copy == expected), end)
        assert bytes(query) == expected and held[pos+1:] == copy
        return result

    data, pos, counts = bytearray([0]), 0, Counter()
    with patch.object(table, "probe_record", inspect):
        while pile[pos]:
            (n, m, bits, pos), copy = frame.reader(clock, pile, pos+1, stats, "raw")
            raw = table.tagged(n, m, bits)
            assert raw == copy
            # Archive raw fields use the Python score bit. Packed child keys
            # use its complement, the selection bit expected by the guard.
            key = table.reference(prod.canonical(b, raw))
            table.place(b, key, data, counts)
    assert pos+1 == len(pile)
    stats.update(hits=counts["hits"], misses=counts["misses"])
    return bytes(data)


def shift(clock, tape, suffix, waits):
    """Transfer to the shared waiting stack or read one table back from it."""
    out, pos, bill = bytes([0])+suffix, 0, 5
    before = waits["payment"]
    while tape[pos]:
        (n, m, bits, pos), copy = frame.reader(clock, tape, pos+1, waits, "moves")
        assert copy == table.tagged(n, m, bits)
        bill += 12*(len(copy)+1)
        out = bytes([1])+copy+out
    assert bill-5 <= waits["payment"]-before
    waits.update(turns=1, handling=bill, empty=pos == 0)
    return out, tape[pos+1:]


def stress():
    from itertools import product
    tests, clock = Counter(), [1]
    field = table.tagged(0, 0, bytes(2+(7+1).bit_length()))
    rows = [bytes([0]), bytes([1])+field+bytes([0]),
            bytes([1])+field+bytes([1])+field[:-1]+bytes([1, 0])]
    for size in range(6):
        for bits in product((0, 1), repeat=size):
            for i, j in product(rows, repeat=2):
                a, rest = shift(clock, i, bytes(bits), tests)
                b, other = shift(clock, j, a, tests)
                y, restored = shift(clock, b, b"", tests)
                x, end = shift(clock, restored, b"", tests)
                assert not rest and not other and restored == a
                assert (x, y, end, clock) == (i, j, bytes(bits), [1])
                assert len(b) == size+len(i)+len(j)
                tests["cases"] += 1
    assert tests["cases"] == 567
    print("Nested stack", tests)


def direct(tree, param, clocks, v, s, m, stats, scans, writer, waits, tail, driver=None):
    b = len(param.live)
    built, accounting = [], Counter()

    def fresh():
        stack = spool.Stack(writer)
        stack.push(0)
        return stack

    def prepend(xs, target):
        temp = fresh()
        for bit in xs:
            temp.tag(bit)
        temp.pump(target.tag)

    archive = fresh()

    def visit(node, stack):
        op, children = node
        kind = op[0]
        archive.tag(bool(children))
        archive.tag(len(children) == 2)
        if kind == "join":
            first, initial = visit(children[0], stack)
            parked, rest = shift(clocks[0], first, initial, waits)
            assert len(parked) == len(first)+len(stack) and not rest
            waits["high"] = max(waits["high"], len(parked))
            second, returned = visit(children[1], parked)
            left, suffix = shift(clocks[0], returned, b"", waits)
            assert left == first and suffix == stack
            tapes = [left, second]
        elif children:
            child, suffix = visit(children[0], stack)
            tapes = [child]
        else:
            suffix, tapes = stack, []
        assert suffix == stack
        return close(op, tapes, None), suffix

    def close(op, tapes, source):
        kind = op[0]
        rows, items, pile, raw, acts = (fresh() for _ in range(5))
        edge = kind == "edge"
        bus = prod.layout.orient(gate.Gates(), v, op[3]) if edge else [0]*(2*v)

        def send(keys):
            states = tuple(recover(b, k) for k in keys)

            def trials():
                return list(trial.measured(b, op, states, accounting, True))

            if kind in ("join", "add"):
                actual = filtered(b, param, keys, states, stats)
                with patch.object(trial.admission, "stream_codes", return_value=actual) as read:
                    outputs = trials()
                    read.assert_called_once()
            elif kind == "leaf":
                outputs = trials()
            else:
                with guarded(b, op, keys[0], stats, source):
                    outputs = trials()
            stats["empty"] += not outputs
            for row, take, sign in reversed(outputs):
                field = table.output_row(row, prod.keys.tag(row), Counter())
                seed = bytes([edge, take, *bus, *gate.wires(s, 1 << (s-1)),
                              *gate.wires((m+1)**2, sign << ((m+1)*take))])
                pile.tag(1)
                tmp = fresh()
                for bit in field:
                    pile.tag(bit)
                    tmp.tag(bit)
                tmp.pump(raw.tag)
                prepend(seed, acts)
                rows.push(1)
                items.push(1)

        def sweep(keys):
            i = len(keys)
            if i == len(tapes):
                send(keys)
                return

            def step(key):
                items.push(0)
                sweep((*keys, key))
                items.header(acts)
                items.push(1)

            tape = tapes[i]
            check = list(table.read(b, tape, Counter()))
            meter = scans[kind in ("add", "join")]
            tapes[i] = slot.loads.round_trip(clocks[i], tape, check, b"", step, meter)
            assert tapes[i] == tape

        sweep(())
        rows.header(raw)
        items.header(acts)
        raw.pump(archive.tag)
        acts.pump(archive.tag)
        out = fresh()
        pile.pump(out.push)
        stored = collect(b, clocks[0], out.cells[::-1], stats)
        assert clocks[0] == clocks[1] == [1]*b
        built.append(stored)
        return stored

    if driver is None:
        _, end = visit(tree, b"")
        assert not end
    else:
        driver(archive, close)
    result = spool.Stack(writer, tail)
    archive.pump(result.push)
    return result.cells[::-1], built


def replay():
    stats, prefix, writer = Counter(), Counter(), Counter()
    scans, waits = [Counter(), Counter()], Counter()
    for edges, bags in slot.loads.fixtures():
        q = max((x for bag in bags for x in bag), default=-1)+1
        tree = prod.link.radix.normalize(q, edges, bags, [None]+[0]*(len(bags)-1))
        b = max(1, max(len(node.bag) for node in tree))
        m, v, s = len(edges), max(1, q.bit_length()), max(1, len(edges).bit_length())+8
        names = slot.allocation.named(tree, v, len(tree)-1)
        dense = bytes(q*(q+1)//2*(4+s))
        src, param, left, right = slot.split(tag(b-1)+names+dense, (0, 1), prefix)
        outline, data, _ = slot.allocation.translate(src, v, b, len(tree))
        parsed, _, _, rest = prod.read(bytes(outline)+data, q, b, v, s, len(tree))
        assert src == names+dense and data == dense and not rest
        script, stored = direct(parsed, param, (left, right), v, s, m, stats, scans, writer, waits, slot.TAIL)
        with patch.object(prod, "trials", lambda *args: trial.measured(*args, True)):
            expected, tables = prod.produce(parsed, b, v, s, m, Counter())
        assert script == expected+slot.TAIL
        assert stored == [table.write(b, xs) for xs in tables]
        stats.update(trees=1, nodes=len(stored), script=len(expected), stored=sum(map(len, stored)))
    assert stats["trees"] == 13 and stats["nodes"] == 129
    assert stats["popped"] == stats["passed"] == 461 and stats["proposals"] == 38541
    assert stats["raw"] == 2042 and stats["hits"] == 59 and stats["script"] == 152043
    scheduled = prefix["work"]+scans[1]["frame_work"]+sum(stats[k] for k in (
        "marker_work", "inspect_work", "work", "dimensions", "filters"))
    assert scheduled == 1497854347 and stats["guard"] == 4953615
    measured = scheduled+scans[0]["frame_work"]+stats["guard"]+stats["payment"]
    assert measured == 8059083299 and waits["turns"] == 8
    measured += waits["payment"]+waits["handling"]
    archive = sum(writer.values())
    print("Waiting stack", waits)
    assert archive <= 40*stats["script"]+5*stats["trees"]
    print("Direct traversal", stats)
    print("Add and join", scans[1], "edge and forget", scans[0])
    print("Scheduled", scheduled, "direct", measured, "writer", archive, "combined", measured+archive)


if __name__ == "__main__":
    stress()
    replay()
