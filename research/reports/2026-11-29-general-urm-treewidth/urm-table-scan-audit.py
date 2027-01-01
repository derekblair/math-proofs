"""Replay framed child tables, raw pops and first-hit insertions.

The trial audit builds each representative tape from the raw stack. The
separate fixed-width staging of an insertion or join still runs afterwards.
"""
from collections import Counter, deque
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path


spec = spec_from_file_location("admission", Path(__file__).with_name("urm-code-audit.py"))
admission = module_from_spec(spec)
spec.loader.exec_module(admission)
keys = admission.load("key-bits")


def write(b, rows):
    d = (7*b+1).bit_length()
    tape = bytearray()
    for bag, edges in rows:
        tape.append(1)
        for size in (len(keys.radix.slots.ghosts(edges)), len(edges)):
            tape.extend([1]*size)
            tape.append(0)
        tape.extend(admission.write_child(b, d, (bag, edges)))
    tape.append(0)
    return tape


def records(b, data, stats):
    """Locate rows from bits alone. The suffix may itself start with a row."""
    pos = 0

    def test(field):
        nonlocal pos
        bit = data[pos]
        pos += 1
        stats[field] += 1
        stats["controls"] += 1
        return bit

    def unary():
        count = 0
        while test("tags"):
            count += 1
        return count

    while test("markers"):
        start = pos
        n, m = unary(), unary()
        d = max(7*b+1, b+n+m+1).bit_length()
        end = pos+admission.row_width(b, m, d)
        assert end <= len(data)
        stats["reads"] += end-start+1
        yield start, pos, end, n, m, d
        pos = end
    stats["reads"] += 1


def read(b, data, stats):
    for _, pos, end, n, m, d in records(b, data, stats):
        _, row = admission.parse_child(b, m, d, data[pos:end])
        assert keys.radix.slots.ghosts(row[1]) == set(range(-n, 0))
        yield row


def reference(row):
    # The Python key writer stores the low score bit in place of selection.
    bag, edges = row
    return keys.tag((bag, tuple((x, y, r, 1-f) for x, y, r, f in edges)))


def scan(b, side, rows, totals, suffix=admission.SUFFIX):
    tape = write(b, rows)
    assert tape == b"".join(bytes([1])+reference(row) for row in rows)+bytes([0])
    counts = Counter(scans=1, writes=len(tape), rows=len(rows))
    data = memoryview(tape+suffix)
    for row, expected in zip(read(b, data, counts), rows, strict=True):
        assert row == expected
        yield row
    assert data[counts["reads"]:] == suffix
    assert counts["reads"] == counts["writes"] <= 1+len(rows)*(keys.key_limit(b)+1)
    assert counts["markers"] == len(rows)+1
    assert counts["tags"] == sum(len(keys.radix.slots.ghosts(es))+len(es)+2 for _, es in rows)
    assert counts["controls"] == counts["tags"]+counts["markers"] <= 1+len(rows)*(6*b+3)
    for name, count in counts.items():
        totals["table "+name] += count
    totals[side+" scans"] += 1
    totals[side+" rows"] += len(rows)


def shift(source, target, counts, *, wires=False):
    """Move bits in stack order. The renderer supplies the initial bits on wires."""
    steps = 0
    room = len(source)+len(target)
    while source:
        target.appendleft(source.popleft())
        steps += 1
        assert len(source)+len(target) == room
    if not wires:
        counts["reads"] += steps
    counts["writes"] += steps
    counts["controls"] += steps+1


def probe(query, body, counts):
    """Move only the paired prefix. Restore it above any untouched query tail."""
    room = len(query)
    scratch = deque()
    paired = different = tests = 0
    while True:
        q_end, b_end = not query, paired == len(body)
        tests += 2
        if q_end or b_end:
            if q_end != b_end:
                different = 1
            break
        bit = query.popleft()
        scratch.appendleft(bit)
        assert len(scratch)+len(query) == room
        different |= bit ^ body[paired]
        paired += 1
    counts["paired bits"] += paired
    counts["controls"] += tests
    counts["reads"] += paired
    counts["writes"] += paired
    shift(scratch, query, counts)
    return different ^ 1, 2*paired+1


def check_probes():
    words = [bytes(bits) for k in range(7) for bits in product((0, 1), repeat=k)]
    totals = Counter()
    for key in words:
        query = deque(key)
        for body in words:
            counts = Counter()
            assert probe(query, body, counts) == keys.compare(key, body)
            assert bytes(query) == key
            paired = min(len(key), len(body))
            assert counts["paired bits"] == paired
            assert counts["reads"] == counts["writes"] == 2*paired
            assert counts["controls"] == 3*(paired+1)
            totals.update(counts)
            totals["probes"] += 1
    print("Query restoration", totals)


@cache
def ripple(word, delta):
    """Reuse identical bit transitions in Python but charge every invocation."""
    circuit = admission.score.gate.Gates()
    low, carry = circuit.ripple(word, delta)
    assert admission.value(low)+(carry << len(word)) == admission.value(word)+admission.value(delta)
    return tuple(low), carry, circuit.count


def raw_fixed(width, tape, pos, counts):
    """Return the consumed prefix. Test carry even on the final step."""
    ones = (1,)*len(width)
    fixed = bytearray()
    while True:
        width, carry, gates = ripple(width, ones)
        counts["length gates"] += gates
        counts["carry tests"] += 1
        counts["controls"] += 1
        if not carry:
            assert width == ones
            break
        if pos == len(tape):
            break
        fixed.append(tape[pos])
        counts["reads"] += 1
        pos += 1
    return bytes(fixed), pos


def raw_price(b):
    d, limit = (7*b+1).bit_length(), keys.key_limit(b)
    return 5*d*6*b+5*limit.bit_length()*(limit-(3*b+1))


def raw_row(b, tape, pos, counts):
    """Fetch one unmarked payload from a description, raw stack or child table."""
    d, h = (7*b+1).bit_length(), keys.key_limit(b).bit_length()
    unit = tuple(admission.wires(d, 1))
    stride = tuple(admission.wires(h, 1+3*d))

    def unary(edges):
        nonlocal pos, width
        word = (0,)*d
        while True:
            bit = tape[pos]
            pos += 1
            counts["tags"] += 1
            counts["controls"] += 1
            counts["reads"] += 1
            if not bit:
                return admission.value(word)
            word, carry, gates = ripple(word, unit)
            assert not carry
            counts["tag gates"] += gates
            if edges:
                width, carry, gates = ripple(width, stride)
                assert not carry
                counts["length gates"] += gates

    width = tuple(admission.wires(h, b*(2+d)))
    n, m = unary(False), unary(True)
    assert n <= 3*b and m <= 3*b
    assert admission.value(width) == admission.row_width(b, m, d)
    fixed, pos = raw_fixed(width, tape, pos, counts)
    assert len(fixed) == admission.value(width) <= admission.row_limit(b, d)
    return n, m, fixed, pos


def raw_records(b, tape, counts):
    """Only stacks and child tables have a marker before each record."""
    pos = 0
    while True:
        marker = tape[pos]
        pos += 1
        counts["markers"] += 1
        counts["controls"] += 1
        counts["reads"] += 1
        if not marker:
            return
        n, m, fixed, pos = raw_row(b, tape, pos, counts)
        yield n, m, fixed, pos


def checked_records(b, tape, counts):
    """Compare each word read with the natural reader, stopping before the suffix."""
    old = Counter()
    d, h = (7*b+1).bit_length(), keys.key_limit(b).bit_length()
    tag_gates = length_gates = 0
    for result, ref in zip(raw_records(b, tape, counts), records(b, tape, old), strict=True):
        n, m, fixed, pos = result
        start, first, end, u, v, w = ref
        assert (n, m, fixed, pos, d) == (u, v, tape[first:end], end, w)
        tag_gates += 5*d*(u+v)
        length_gates += 5*h*(end-start-u-1)
        assert counts["tag gates"] == tag_gates and counts["length gates"] == length_gates
        assert counts["carry tests"] == end-old["controls"]+old["markers"]
        yield result
    for name in ("reads", "markers", "tags"):
        assert counts[name] == old[name]
    rows = old["markers"]-1
    assert counts["controls"] == old["controls"]+counts["carry tests"] == old["reads"]+rows
    assert counts["carry tests"] <= rows*(admission.row_limit(b, d)+1)
    counts["gates"] = counts["tag gates"]+counts["length gates"]
    assert counts["gates"] == tag_gates+length_gates <= rows*raw_price(b)


def tagged(n, m, fixed):
    return bytes([1]*n+[0]+[1]*m+[0])+fixed


def output_tags(b, n, m, fixed, counts):
    """Write the carry on every decrement, including both final zeroes."""
    d = max(7*b+1, b+n+m+1).bit_length()
    bits, charge = bytearray(), 0
    for size in (n, m):
        word = tuple(admission.wires(d, size))
        for _ in range(1 << d):
            word, carry, gates = ripple(word, (1,)*d)
            bits.append(carry)
            charge += gates
            if not carry:
                break
        else:
            raise AssertionError("tag writer exhausted its fuel")
    assert len(bits) == n+m+2 and charge == 5*d*len(bits)
    counts["controls"] += len(bits)
    counts["gates"] += charge
    counts["rows"] += 1
    result = bytes(bits)+fixed
    assert result == tagged(n, m, fixed)
    return result


def output_row(row, expected, counts):
    bag, edges = row
    n, m = len(keys.radix.slots.ghosts(edges)), len(edges)
    assert max(n, m) <= 3*len(bag)
    result = output_tags(len(bag), n, m, expected[n+m+2:], counts)
    assert result == expected
    return result


def check_tag_words():
    stats = Counter()
    for d in range(1, 10):
        # These first dimensions force exactly d bits at b = 0.
        for n in range((1 << (d-1))-1, (1 << d)-1):
            for suffix in (b"", b"\x01\x00\x01"):
                assert output_tags(0, n, 0, suffix, stats) == tagged(n, 0, suffix)
    assert stats["rows"] == 1022
    print("Tag writer beyond producer bounds", stats)


def raw_payloads(b, stack, counts):
    for n, m, fixed, pos in checked_records(b, stack, counts):
        yield tagged(n, m, fixed), pos


def probe_record(b, tape, pos, held, query, counts, *, bounded=True):
    """Consume one marker. A stop has no comparison and returns None."""
    marker = tape[pos]
    pos += 1
    counts["reads"] += 1
    counts["markers"] += 1
    counts["controls"] += 1
    if not marker:
        return None, pos
    held.append(marker)
    counts["writes"] += 1
    assert len(held) == pos

    # Each table bit goes directly to scratch. Even an exhausted query
    # must allow the reader to finish the tags and the fixed fields.
    room = len(query)
    scratch = deque()
    different = steps = 0

    def take():
        nonlocal pos, different, steps
        bit = tape[pos]
        pos += 1
        held.append(bit)
        steps += 1
        if query:
            x = query.popleft()
            scratch.appendleft(x)
            different |= x ^ bit
        else:
            different = 1
        assert len(held) == pos and len(query)+len(scratch) == room
        assert len(scratch) == min(steps, room)
        return bit

    while take():
        pass
    n = steps-1  # For the reference only.
    if bounded:
        limit = keys.key_limit(b)
        d, w = limit.bit_length(), (7*b+1).bit_length()
        word = tuple(admission.wires(d, b*(2+w)))
        stride = tuple(admission.wires(d, 1+3*w))
        ones = (1,)*d
        gates = 0
        while take():
            word, carry, charge = ripple(word, stride)
            gates += charge
            assert not carry
        m = steps-n-2
        assert n <= 3*b and m <= 3*b
        width = admission.row_width(b, m, w)
        assert admission.value(word) == width
        assert steps+width <= limit < 1 << d
        while True:
            word, carry, charge = ripple(word, ones)
            gates += charge
            if not carry:
                assert word == ones
                break
            take()
        assert gates == 5*d*(m+width+1) <= 5*d*(limit-(3*b+1))
        counts["width gates"] += gates
    else:
        # Keep the old general parser for deliberately oversized test frames.
        while take():
            pass
        m = steps-n-2
        assert n > 3*b or m > 3*b
        width = admission.row_width(b, m, max(7*b+1, b+n+m+1).bit_length())
        for _ in range(width):
            take()
    assert steps == n+1+m+1+width
    counts["tags"] += n+m+2
    counts["controls"] += n+m+2+width+1
    if query:
        different = 1
    counts["controls"] += steps+1  # Query availability, including the final test.
    paired = len(scratch)
    counts["reads"] += steps+paired
    counts["writes"] += steps+paired
    counts["paired bits"] += paired
    counts["comparison gates"] += 2*paired+1
    shift(scratch, query, counts)
    counts["probes"] += 1
    counts["controls"] += 1  # Hit decision.
    return different ^ 1, pos


def check_raw_fixed():
    """All small lengths, including truncated sources at every position."""
    stats = Counter()
    tapes = [bytes(bits) for k in range(7) for bits in product((0, 1), repeat=k)]
    for h in range(1, 6):
        for width in range(1 << h):
            word = tuple(admission.wires(h, width))
            for tape in tapes:
                counts = Counter()
                fixed, end = raw_fixed(word, tape, 0, counts)
                assert fixed == tape[:width] and tape[end:] == tape[width:]
                assert counts["reads"] == len(fixed) == end
                assert counts["controls"] == counts["carry tests"] == end+1
                assert counts["length gates"] == 5*h*(end+1)
                stats["short" if width > len(tape) else "complete"] += 1
                stats.update(counts)
    assert stats["short"]+stats["complete"] == 7874
    print("Raw fixed prefixes", stats)


def check_framed():
    """Include arbitrary fixed bits, even endpoints with no available vertex."""
    stats = Counter()
    raw = Counter()
    words = [bytes(bits) for k in range(7) for bits in product((0, 1), repeat=k)]
    prefix = b"\x01\x00\x01"
    suffixes = (b"", b"\x00", b"\x01\x00\x00\x00")
    # Fixed widths are given independently of the reader.
    for b, n, m, width in ((0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 7), (1, 0, 0, 6)):
        bounded = n <= 3*b and m <= 3*b
        tags = bytes([1]*n+[0]+[1]*m+[0])
        for bits in product((0, 1), repeat=width):
            body = tags+bytes(bits)
            j = len(body)+1
            if bounded:
                for suffix in suffixes:
                    data = b"\x01"+body+suffix
                    assert next(raw_records(b, data, raw)) == (n, m, bytes(bits), j)
                    assert data[j:] == suffix
            last_diff = body[:-1]+bytes([body[-1] ^ 1])
            for key in dict.fromkeys(words+[body, last_diff, body[:-1], body+b"\x00"]):
                for suffix in suffixes:
                    data = prefix+b"\x01"+body+suffix
                    held, query, counts = bytearray(prefix), deque(key), Counter()
                    hit, pos = probe_record(b, data, len(prefix), held, query, counts, bounded=bounded)
                    if bounded:
                        assert counts["width gates"] == 5*keys.key_limit(b).bit_length()*(m+width+1)
                        stats["bounded probes"] += 1
                    assert (hit, counts["comparison gates"]) == keys.compare(key, body)
                    assert bytes(query) == key and held == data[:pos] and data[pos:] == suffix
                    paired = min(len(key), len(body))
                    assert counts["paired bits"] == paired and counts["tags"] == len(tags)
                    # This comparison stops before the table scratch is popped.
                    assert counts["reads"] == counts["writes"] == j+2*paired
                    assert counts["controls"] == 2*j+paired+3
                    stats.update(counts)
                    stats["hits"] += hit
                    stats["zero width"] += width == 0
    assert stats["probes"] == 76218 and stats["hits"] == 582 and stats["zero width"] == 762
    assert stats["bounded probes"] == 25533 and stats["width gates"] == 5285730
    assert raw["markers"] == 195 and raw["carry tests"] == 3*(1+64*7)
    print("Framed probes", stats)


def check_widths():
    """Cover every tag pair up to the producer bounds, including equality at K."""
    stats = Counter()
    raw_stats = Counter()
    payload_stats = Counter()
    writers = Counter()
    suffix = b"\x01\x00\x00\x00"
    for b in range(9):
        limit = keys.key_limit(b)
        for n, m in product(range(3*b+1), repeat=2):
            w = max(7*b+1, b+n+m+1).bit_length()
            k = 2*b+2*m*w+m+(b+m)*w
            body = bytes([1]*n+[0]+[1]*m+[0])+bytes(i % 2 for i in range(k))
            assert (len(body) == limit) == (n == m == 3*b)
            data = b"\x01"+body+suffix
            held, query, counts = bytearray(), deque(body), Counter()
            hit, pos = probe_record(b, data, 0, held, query, counts)
            assert hit and data[pos:] == suffix and held == data[:pos] and bytes(query) == body
            assert counts["width gates"] == 5*limit.bit_length()*(m+k+1)
            maximum = 5*limit.bit_length()*(limit-(3*b+1))
            assert (counts["width gates"] == maximum) == (m == 3*b)
            raw = Counter()
            u, v, fixed, end = next(raw_records(b, data, raw))
            assert (u, v, fixed) == (n, m, body[n+m+2:])
            assert data[end:] == suffix and raw["reads"] == end == pos
            assert raw["tag gates"] == 5*w*(n+m)
            assert raw["length gates"] == counts["width gates"]
            assert raw["carry tests"] == k+1 and raw["controls"] == end+1
            raw["gates"] = raw["tag gates"]+raw["length gates"]
            assert (raw["gates"] == 5*w*6*b+maximum) == (n == m == 3*b)
            assert (raw["carry tests"] == admission.row_limit(b, w)+1) == (m == 3*b)
            # A description frame puts all its count bits before the rows.
            # Read directly after the zero delimiter, including the b=0 case.
            header = b"\x01\x00"
            plain = Counter()
            unmarked = header+body+suffix
            assert raw_row(b, unmarked, len(header), plain) == (n, m, fixed, len(header)+len(body))
            assert unmarked[len(header)+plain["reads"]:] == suffix
            plain["gates"] = plain["tag gates"]+plain["length gates"]
            assert plain+Counter(markers=1, controls=1, reads=1) == raw
            assert plain["tags"] <= len(body) and plain["carry tests"] <= len(body)
            payload_stats.update(plain)
            output = Counter()
            assert output_tags(b, u, v, fixed+suffix, output) == body+suffix
            assert output["controls"] == raw["tags"]
            assert output["gates"] == raw["tag gates"]+10*w
            assert (output["gates"] == 5*w*(6*b+2)) == (n == m == 3*b)
            assert raw["controls"]+3*output["controls"] <= 4*(limit+1)+2
            writers.update(output)
            raw_stats.update(raw)
            stats["at gate limit"] += m == 3*b
            stats.update(counts)
            stats["at limit"] += len(body) == limit
    assert stats["probes"] == 2061 and stats["at limit"] == 9
    assert stats["at gate limit"] == 117
    assert stats["width gates"] == 22654270
    assert raw_stats["gates"] == 23799370 and raw_stats["carry tests"] == 467165
    print("Bounded tag pairs", stats)
    print("Bounded raw pops", raw_stats)
    print("Unmarked description rows", payload_stats)
    print("Bounded output tags", writers)


def place(b, key, tape, counts, *, room=None):
    """Move the entire examined prefix, including a hit, through a bit stack."""
    # The caller has subtracted the pending raw stack from the allowance.
    if room is None:
        room = len(tape)+1+len(key)
    held = bytearray()
    rebuilt = deque()
    scratch, query = deque(), deque()
    shift(deque(key), scratch, counts, wires=True)
    shift(scratch, query, counts)
    assert bytes(query) == key
    counts["query bits"] += len(query)
    consumed = 0
    while True:
        assert len(held)+len(tape)-consumed+1+len(query) <= room
        hit, consumed = probe_record(b, tape, consumed, held, query, counts)
        assert bytes(query) == key
        if hit is None:
            counts["misses"] += 1
            rebuilt.append(0)
            shift(query, scratch, counts)
            shift(scratch, rebuilt, counts)
            rebuilt.appendleft(1)
            counts["writes"] += 2  # The body was written by the second shift.
            break
        if hit:
            counts["hits"] += 1
            while query:
                query.popleft()
                counts["reads"] += 1
                counts["controls"] += 1
            counts["controls"] += 1
            break
    assert not query and not scratch
    counts["held bits"] += len(held)
    counts["reads"] += len(held)
    counts["writes"] += len(held)
    counts["controls"] += len(held)+1
    assert len(held)+len(rebuilt)+len(tape)-consumed <= room
    while held:
        rebuilt.appendleft(held.pop())
        assert len(held)+len(rebuilt)+len(tape)-consumed <= room
    # The stack model leaves the unexamined suffix in place. Python's
    # bytearray may move it internally when the new prefix is longer.
    tape[:consumed] = rebuilt
    return tape


def check_budget(b, positions, counts):
    limit = keys.key_limit(b)
    width = limit+1
    assert counts["reads"]+counts["writes"] <= positions*8*width
    assert counts["controls"] <= positions*(4*width+2)
    assert counts["width gates"] <= counts["probes"]*5*limit.bit_length()*(limit-(3*b+1))


def width_price(b, row):
    # Of all unmarked bits, only the first unary field is absent from
    # the count of ripple calls. The last zero test replaces the second delimiter.
    n = len(keys.radix.slots.ghosts(row[1]))
    return 5*keys.key_limit(b).bit_length()*(len(reference(row))-n-1)


def check_collection(raw, inserts, emitted, stored, probes, gates, raw_size, table_size):
    """Reconstruct both totals without a query length or paired-bit counter."""
    traffic = sum(c["reads"]+c["writes"] for c in (raw, inserts))
    tests = raw["controls"]+inserts["controls"]
    held = inserts["held bits"]
    assert traffic+2*probes+4*emitted+6 == 6*raw_size+4*held+2*gates+3*table_size
    assert 2*tests+8 == (2*raw["controls"]+5*probes+6*held+gates
                         +6*raw_size+2*emitted+2*table_size+2*stored)
    # Eliminate the total length of the probed prefix from the check.
    assert 4*tests+4*gates+6*raw_size+5*table_size == (
        3*traffic+4*raw["controls"]+16*probes+16*emitted+4*stored+2)
    # With the carry tests included, dimensions drop out altogether.
    assert 4*tests+4*gates+2*raw_size+5*table_size == (
        3*traffic+16*probes+20*emitted+4*stored+2)


def turn(b, tape, counts, rows=None):
    """Push whole marked records onto a new stack, preserving bit order inside each."""
    target = deque([0])
    start = 0
    for n, m, fixed, end in checked_records(b, tape, counts):
        # Relay the delimiter and dimension bits consumed by the reader.
        # Reconstruct from the counts only for the independent comparison.
        assert tape[start:end] == b"\x01"+tagged(n, m, fixed)
        target.extendleft(reversed(tape[start:end]))
        start = end
        assert len(target)+len(tape)-end == len(tape)+1
        if rows is not None:
            _, row = admission.parse_child(b, m, (7*b+1).bit_length(), fixed)
            assert keys.radix.slots.ghosts(row[1]) == set(range(-n, 0))
            rows.appendleft(row)
    counts["writes"] += len(target)
    return bytearray(target)


class TapeTables:
    """The caller receives a marked bit string at each node, even the root."""

    def __init__(self, totals):
        self.totals = totals

    def collect(self, b, payloads, canonical, rows, tests, gates):
        # Raw Python payloads use the low score bit. The canonicalizer
        # converts that convention before the stored selection field.
        stack = b"\x00"
        for bits in payloads:
            stack = b"\x01"+bits+stack
        return self.drain(b, stack, len(payloads), canonical, rows, tests, gates)

    def drain(self, b, stack, count, canonical, rows, tests, gates):
        raw = Counter(writes=len(stack))
        table = bytearray([0])
        inserts = Counter(writes=1)
        writer = Counter()
        # At each boundary the popped raw suffix pays for the live
        # representatives. Empty input initially has just the two stops.
        live = len(stack)+len(table)
        self.totals["boundaries"] += 1
        # Each intermediate table is a prefix of the final reference rows.
        # Stop at the first hit or the length installed before this query.
        order = {row: i for i, row in enumerate(rows)}
        prices = [0]
        for row in rows:
            prices.append(prices[-1]+width_price(b, row))
        row_count = expected = 0
        for payload, end in raw_payloads(b, stack, raw):
            key = canonical(b, payload)
            pending = len(stack)-end
            assert order[key] <= row_count
            expected += prices[min(order[key]+1, row_count)]
            row_count += order[key] == row_count
            bits = output_row(key, reference(key), writer)
            table = place(b, bits, table, inserts, room=live-pending)
            assert inserts["misses"] == row_count
            assert inserts["width gates"] == expected
            next_live = len(stack)-end+len(table)
            assert next_live <= live
            self.totals["boundaries"] += 1
            self.totals["strict decreases"] += next_live < live
            live = next_live
        assert live == 1+len(table)
        assert raw["reads"] == len(stack)
        assert raw["markers"] == count+1
        assert inserts["hits"] + inserts["misses"] == count
        assert inserts["misses"] == len(rows)
        assert inserts["probes"] == tests and inserts["comparison gates"] == gates
        assert inserts["markers"] == tests+len(rows)
        assert table == write(b, rows)
        held = inserts["held bits"]
        q = len(stack)-count-1
        installed = len(table)-len(rows)-1
        paired = inserts["paired bits"]
        assert inserts["query bits"] == q and gates == 2*paired+tests
        assert inserts["reads"] == 2*held+len(rows)+2*q+installed+2*paired
        assert inserts["writes"] == inserts["reads"]+len(table)
        extra = 3*(q+count)+count+installed+2*len(rows)
        assert inserts["controls"] == 3*held+paired+3*tests+extra
        check_collection(raw, inserts, count, len(rows), tests, gates, len(stack), len(table))
        assert writer["controls"] == raw["tags"] and writer["rows"] == count
        assert writer["gates"] == raw["tag gates"]+10*(7*b+1).bit_length()*count
        check_budget(b, 1+2*count+tests, raw+inserts+Counter(controls=3*writer["controls"]))
        for name, amount in writer.items():
            self.totals["collection writer "+name] += amount
        for kind, counts in (("stack", raw), ("insert", inserts)):
            for name, amount in counts.items():
                self.totals[kind+" "+name] += amount
        self.totals["stores"] += 1
        self.totals["stored bits"] += len(table)
        return table

    def scan(self, b, side, tape):
        # Python buffers the rows from the second pass to present the
        # right fold in the forward order required by the trial generator.
        first, second = Counter(), Counter()
        scratch = turn(b, tape, first)
        rows = deque()
        restored = turn(b, scratch, second, rows)
        assert first == second and first["reads"] == first["writes"] == len(restored)
        assert restored == tape[:len(restored)]
        # Retain any suffix. Each subsequent right scan receives this
        # rebuilt prefix through the same mutable object.
        tape[:len(restored)] = restored
        counts = first+second
        counts.update(scans=1, rows=len(rows))
        assert counts["reads"]+counts["writes"] <= (len(rows)+1)*4*(keys.key_limit(b)+1)
        assert counts["controls"] == 2*(len(restored)+len(rows))
        assert counts["markers"]+counts["tags"] <= (len(rows)+1)*2*(6*b+3)
        check_budget(b, len(rows)+1, counts)
        for name, count in counts.items():
            self.totals["table "+name] += count
        self.totals[side+" scans"] += 1
        self.totals[side+" rows"] += counts["rows"]
        return iter(rows)


def check_stack(b, rows, storage):
    # Keep first representatives in reverse emission order. The fixture
    # renderer is the identity on the chosen rows, including duplicates.
    by_key = {keys.tag(v): v for v in rows}
    expected, counts = [], Counter()
    for row in reversed(rows):
        if keys.scan(row, expected, counts) == len(expected):
            expected.append((keys.tag(row), row))
    ordered = [v for _, v in expected]
    tape = storage.collect(b, list(map(keys.tag, rows)), lambda _, bits: by_key[bits],
                           ordered, counts["tests"], counts["gates"])
    assert list(storage.scan(b, "recovered", tape)) == ordered


def check_place(b, rows, candidate, tail, stats):
    counts = Counter()
    key = reference(candidate)
    actual = place(b, key, write(b, rows)+tail, counts)
    hit = candidate in rows
    skipped = rows[:rows.index(candidate)] if hit else rows
    seen = skipped + ([candidate] if hit else [])
    assert actual == write(b, rows if hit else rows+[candidate])+tail
    assert counts["probes"] == len(seen)
    held = sum(1+len(reference(v)) for v in seen)
    assert counts["held bits"] == held
    q = len(key)
    paired = sum(min(len(reference(v)), q) for v in seen)
    assert counts["paired bits"] == paired
    assert counts["reads"] == 2*held+2*paired+(2*q if hit else 3*q+1)
    assert counts["writes"] == 2*held+2*paired+(2*q if hit else 4*q+2)
    assert counts["tags"] == sum(2+len(keys.radix.slots.ghosts(es))+len(es) for _, es in seen)
    terminal = 3*(q+1)+1 if hit else 4*(q+1)+2
    assert counts["controls"] == 3*held+paired+3*len(seen)+terminal
    assert counts["comparison gates"] == 2*paired+len(seen)
    assert counts["width gates"] == sum(width_price(b, row) for row in seen)
    check_budget(b, len(seen)+1, counts)
    stats["placements"] += 1
    stats["hits"] += hit


def scan_price(b, rows):
    """Predict two complete passes from the original rows alone."""
    d, h = (7*b+1).bit_length(), keys.key_limit(b).bit_length()
    price = Counter(reads=2, writes=2, markers=2, controls=2)
    for _, es in rows:
        n, m = len(keys.radix.slots.ghosts(es)), len(es)
        k = 2*b+m+(b+3*m)*d
        j = 3+n+m+k
        price.update(reads=2*j, writes=2*j, markers=2, tags=2*(n+m+2), controls=2*(j+1))
        price["carry tests"] += 2*(k+1)
        price["tag gates"] += 2*5*d*(n+m)
        price["length gates"] += 2*5*h*(m+k+1)
    price["gates"] = price["tag gates"]+price["length gates"]
    return price


def check_restore(b, side, tape, rows, storage):
    original = bytes(tape)
    expected = write(b, rows)
    assert original.startswith(expected)
    assert turn(b, tape, Counter()) == write(b, reversed(rows))
    before = storage.totals.copy()
    result = list(storage.scan(b, side, tape))
    delta = storage.totals-before
    assert tape == original and result == rows
    assert delta["table reads"] == delta["table writes"] == 2*len(expected)
    assert delta["table controls"] == 2*(len(expected)+len(rows))
    for name, count in scan_price(b, rows).items():
        assert delta["table "+name] == count
    return result


def check_pair(left, right, tail, stats, storage):
    # Concatenation has no separator other than the table's own stop.
    data = memoryview(write(1, left)+write(1, right)+tail)
    counts = Counter()
    for rows in left, right:
        assert list(read(1, data[counts["reads"]:], counts)) == rows
    assert data[counts["reads"]:] == tail
    # A join repeats the right charge for each left key, even on a miss.
    before = stats.copy()
    groups = [(x, list(scan(1, "right", right, stats, tail)))
              for x in scan(1, "left", left, stats, tail)]
    assert groups == [(x, right) for x in left]
    delta = stats-before

    def bits(rows):
        return 1+sum(1+len(reference(row)) for row in rows)

    def decisions(rows):
        return 1+sum(3+len(keys.radix.slots.ghosts(es))+len(es) for _, es in rows)

    assert delta["table reads"] == delta["table writes"] == bits(left)+len(left)*bits(right)
    assert delta["table controls"] == decisions(left)+len(left)*decisions(right)
    assert delta["table markers"] == len(left)+1+len(left)*(len(right)+1)
    # The same right store is used repeatedly, including a stop-only
    # store. In each direction leave the other table and the suffix intact.
    lstore = write(1, left)+write(1, right)+tail
    rstore = write(1, right)+write(1, left)+tail
    before = storage.totals.copy()
    restored = [(x, check_restore(1, "right", rstore, right, storage))
                for x in check_restore(1, "left", lstore, left, storage)]
    assert restored == groups
    paid = storage.totals-before
    assert paid["left scans"] == 1 and paid["right scans"] == len(left)
    x, y = scan_price(1, left), scan_price(1, right)
    for name in x.keys() | y.keys():
        assert paid["table "+name] == x[name]+len(left)*y[name]
    transfers = paid["table reads"]+paid["table writes"]
    assert 2*paid["table controls"] == transfers+4*len(left)*(1+len(right))
    stats["no right scan"] += not left
    stats["empty right scans"] += len(left) if not right else 0
    stats["pair checks"] += 1


def main():
    check_probes()
    check_raw_fixed()
    check_framed()
    check_tag_words()
    check_widths()
    empty = ((), ())
    off = (((-1, 0),), ())
    short = (((1, 1),), ((0, -1, 0, 0),))
    full = (((4, 1),), ((0, -1, 1, 0), (-2, -3, 2, 1), (-3, -2, 2, 0)))
    fixtures = ([], [off], [short, full], [full, off, short, full])
    stack_stats = Counter()
    storage = TapeTables(stack_stats)
    for length in range(6):
        check_stack(0, [empty]*length, storage)
        for rows in product((off, short, full), repeat=length):
            check_stack(1, rows, storage)
    assert stack_stats["stores"] == 370
    assert stack_stats["stack gates"] == 1351240 and stack_stats["stack carry tests"] == 39946
    assert stack_stats["table gates"] == 1487040 and stack_stats["table carry tests"] == 43956
    print("Raw stacks and restored tables", stack_stats)
    stats = Counter()
    restored = Counter()
    storage = TapeTables(restored)
    for k in range(6):
        for suffix in product((0, 1), repeat=k):
            tail = bytes(suffix)
            for rows in ([], [empty], [empty, empty]):
                assert list(scan(0, "zero", rows, stats, tail)) == rows
                check_restore(0, "zero", write(0, rows)+tail, rows, storage)
            for rows in fixtures:
                assert list(scan(1, "unary", rows, stats, tail)) == rows
                check_restore(1, "unary", write(1, rows)+tail, rows, storage)
            for length in range(5):
                for rows in product((off, short, full), repeat=length):
                    for candidate in (off, short, full):
                        check_place(1, list(rows), candidate, tail, stats)
            for rows in ([], [empty], [empty, empty]):
                check_place(0, rows, empty, tail, stats)
            for left, right in product(fixtures, repeat=2):
                check_pair(left, right, tail, stats, storage)
    assert stats["placements"] == 23058 and stats["hits"] == 17136
    assert stats["pair checks"] == 1008
    assert stats["right scans"] == stats["left rows"]
    assert stats["table markers"] == stats["table scans"]+stats["table rows"]
    assert stats["table scans"] == 3213 and stats["table rows"] == 5481
    assert stats["table reads"] == stats["table writes"] == 176148
    assert stats["table controls"] == 36288
    assert stats["no right scan"] == 252 and stats["empty right scans"] == 441
    for name in ("table reads", "table writes", "table markers", "table tags"):
        assert restored[name] == 2*stats[name]
    for side in ("table", "zero", "unary", "left", "right"):
        for field in ("scans", "rows"):
            assert restored[side+" "+field] == stats[side+" "+field]
    assert restored["table controls"] == 2*(stats["table reads"]+stats["table rows"])
    assert restored["table controls"] == 2*stats["table controls"]+restored["table carry tests"]
    assert restored["table tag gates"] == 665280 and restored["table length gates"] == 9211860
    assert restored["table gates"] == 9877140 and restored["table carry tests"] == 290682
    print("Staged scans with suffixes", stats)
    print("Restored scans with suffixes", restored)


if __name__ == "__main__":
    main()
