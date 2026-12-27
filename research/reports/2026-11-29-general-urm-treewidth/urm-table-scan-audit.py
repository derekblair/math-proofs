"""Replay framed child tables, including the dimension tags and final stop.

The trial audit builds each representative tape from the raw stack. The
separate fixed-width staging of an insertion or join still runs afterwards.
"""
from collections import Counter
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


def place(b, key, tape, counts):
    """Rebuild skipped frames. The model shares the suffix at a hit or stop."""
    data = memoryview(tape)
    prefix = bytearray()
    for start, _, end, *_ in records(b, data, counts):
        hit, cost = keys.compare(key, data[start:end])
        counts["probes"] += 1
        counts["controls"] += 1
        counts["comparison gates"] += cost
        if hit:
            counts["hits"] += 1
            break
        prefix.extend(data[start-1:end])
    else:
        counts["misses"] += 1
        start = len(prefix)+1
        prefix.append(1)
        prefix.extend(key)
    counts["writes"] += len(prefix)
    # Python materializes this concatenation. Charge only the new prefix
    # as in the persistent-list model of the Lean draft.
    return prefix + data[start-1:]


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
            table = place(b, reference(key), table, inserts)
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
        work = 1+2*count+tests
        assert sum(c["reads"]+c["writes"] for c in (raw, inserts)) <= work*2*(keys.key_limit(b)+1)
        assert raw["controls"] + inserts["controls"] <= work*(6*b+4)
        for kind, counts in (("stack", raw), ("insert", inserts)):
            for name, amount in counts.items():
                self.totals[kind+" "+name] += amount
        self.totals["stores"] += 1
        return table

    def scan(self, b, side, tape):
        counts = Counter(scans=1)
        for row in read(b, memoryview(tape), counts):
            counts["rows"] += 1
            yield row
        assert counts["reads"] == len(tape)
        for name, count in counts.items():
            self.totals["table "+name] += count
        self.totals[side+" scans"] += 1
        self.totals[side+" rows"] += counts["rows"]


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
    assert counts["reads"] == sum(1+len(reference(v)) for v in seen)+(not hit)
    assert counts["writes"] == sum(1+len(reference(v)) for v in skipped)+(not hit)*(1+len(key))
    assert counts["controls"] == sum(4+len(keys.radix.slots.ghosts(es))+len(es)
                                     for _, es in seen)+(not hit)
    assert counts["comparison gates"] == sum(1+2*min(len(reference(v)), len(key)) for v in seen)
    stats["placements"] += 1
    stats["hits"] += hit


def check_pair(left, right, tail, stats):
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
    stats["pair checks"] += 1


def main():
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
    print("Raw stacks and persistent tables", stack_stats)
    stats = Counter()
    for k in range(6):
        for suffix in product((0, 1), repeat=k):
            tail = bytes(suffix)
            for rows in ([], [empty], [empty, empty]):
                assert list(scan(0, "zero", rows, stats, tail)) == rows
            for rows in fixtures:
                assert list(scan(1, "unary", rows, stats, tail)) == rows
            for length in range(5):
                for rows in product((off, short, full), repeat=length):
                    for candidate in (off, short, full):
                        check_place(1, list(rows), candidate, tail, stats)
            for rows in ([], [empty], [empty, empty]):
                check_place(0, rows, empty, tail, stats)
            for left, right in product(fixtures, repeat=2):
                check_pair(left, right, tail, stats)
    assert stats["placements"] == 23058 and stats["hits"] == 17136
    assert stats["pair checks"] == 1008
    assert stats["right scans"] == stats["left rows"]
    assert stats["table markers"] == stats["table scans"]+stats["table rows"]
    assert stats["table scans"] == 3213 and stats["table rows"] == 5481
    assert stats["table reads"] == stats["table writes"] == 176148
    assert stats["table controls"] == 36288
    print("Child table scans with suffixes", stats)


if __name__ == "__main__":
    main()
