"""Replay framed child tables, including the dimension tags and final stop.

The trial audit builds each representative tape from the raw stack. The
separate fixed-width staging of an insertion or join still runs afterwards.
"""
from collections import Counter, deque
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
    while source:
        target.appendleft(source.popleft())
        steps += 1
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
    for start, _, end, *_ in records(b, tape, counts):
        hit, cost = probe(query, tape[start:end], counts)
        assert bytes(query) == key
        counts["probes"] += 1
        counts["controls"] += 1
        counts["comparison gates"] += cost
        marked = tape[start-1:end]
        held.extend(marked)
        assert len(held)+len(tape)-end+1+len(key) <= room
        counts["writes"] += len(marked)
        counts["controls"] += len(marked)+1
        if hit:
            counts["hits"] += 1
            while query:
                query.popleft()
                counts["reads"] += 1
                counts["controls"] += 1
            counts["controls"] += 1
            consumed = end
            break
    else:
        counts["misses"] += 1
        consumed = len(held)+1
        rebuilt.append(0)
        shift(query, scratch, counts)
        shift(scratch, rebuilt, counts)
        rebuilt.appendleft(1)
        counts["writes"] += 2  # The body was written by the second shift.
    assert not query and not scratch
    counts["held bits"] += len(held)
    counts["reads"] += len(held)
    counts["writes"] += len(held)
    counts["controls"] += len(held)+1
    assert len(held)+len(rebuilt)+len(tape)-consumed <= room
    while held:
        rebuilt.appendleft(held.pop())
    # The stack model leaves the unexamined suffix in place. Python's
    # bytearray may move it internally when the new prefix is longer.
    tape[:consumed] = rebuilt
    return tape


def check_budget(b, positions, counts):
    width = keys.key_limit(b)+1
    assert counts["reads"]+counts["writes"] <= positions*8*width
    assert counts["controls"] <= positions*(6*b+5+5*width)


def check_collection(raw, inserts, emitted, stored, probes, gates, raw_size, table_size):
    """Reconstruct both totals without a query length or paired-bit counter."""
    traffic = sum(c["reads"]+c["writes"] for c in (raw, inserts))
    tests = raw["controls"]+inserts["controls"]
    held, tags = inserts["held bits"], inserts["tags"]
    assert traffic+2*probes+4*emitted+6 == 6*raw_size+4*held+2*gates+3*table_size
    assert 2*tests+8 == (2*raw["controls"]+2*tags+9*probes+4*held+3*gates
                         +6*raw_size+2*emitted+2*table_size+2*stored)


def turn(b, tape, counts, rows=None):
    """Push whole marked records onto a new stack, preserving bit order inside each."""
    target = deque([0])
    for start, pos, end, n, m, d in records(b, tape, counts):
        target.extendleft(reversed(tape[start-1:end]))
        assert len(target)+len(tape)-end == len(tape)+1
        if rows is not None:
            _, row = admission.parse_child(b, m, d, tape[pos:end])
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
        # At each boundary the popped raw suffix pays for the live
        # representatives. Empty input initially has just the two stops.
        live = len(stack)+len(table)
        self.totals["boundaries"] += 1
        for start, _, end, *_ in records(b, stack, raw):
            key = canonical(b, stack[start:end])
            pending = len(stack)-end
            table = place(b, reference(key), table, inserts, room=live-pending)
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
        extra = 3*(q+count)+installed+len(rows)+3*(paired+tests)
        assert inserts["controls"] == inserts["markers"]+inserts["tags"]+2*tests+2*held+count+extra
        check_collection(raw, inserts, count, len(rows), tests, gates, len(stack), len(table))
        check_budget(b, 1+2*count+tests, raw+inserts)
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
        assert counts["controls"] <= (len(rows)+1)*2*(6*b+3)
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
    probes = sum(4+len(keys.radix.slots.ghosts(es))+len(es) for _, es in seen)
    query_tests = (3 if hit else 4)*(q+1)+3*(paired+len(seen))
    assert counts["controls"] == probes+(not hit)+2*held+len(seen)+1+query_tests
    assert counts["comparison gates"] == 2*paired+len(seen)
    check_budget(b, len(seen)+1, counts)
    stats["placements"] += 1
    stats["hits"] += hit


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
    assert delta["table markers"] == 2*(len(rows)+1)
    assert delta["table tags"] == 2*sum(len(keys.radix.slots.ghosts(es))+len(es)+2 for _, es in rows)
    assert delta["table controls"] == delta["table markers"]+delta["table tags"]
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
    restored = [(x, check_restore(1, "right", rstore, right, storage))
                for x in check_restore(1, "left", lstore, left, storage)]
    assert restored == groups
    stats["pair checks"] += 1


def main():
    check_probes()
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
    per_pass = {"table reads", "table writes", "table controls", "table markers", "table tags"}
    for name, count in restored.items():
        assert count == (2 if name in per_pass else 1)*stats[name]
    print("Staged scans with suffixes", stats)
    print("Restored scans with suffixes", restored)


if __name__ == "__main__":
    main()
