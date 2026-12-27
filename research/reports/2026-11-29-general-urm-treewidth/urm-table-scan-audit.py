"""Replay framed child tables, including the dimension tags and final stop.

The trial audit also invokes scan at the producer's group boundaries. The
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


def read(b, data, stats):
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
        n, m = unary(), unary()
        d = max(7*b+1, b+n+m+1).bit_length()
        end = pos+admission.row_width(b, m, d)
        _, row = admission.parse_child(b, m, d, data[pos:end])
        assert keys.radix.slots.ghosts(row[1]) == set(range(-n, 0))
        pos = end
        yield row
    stats["reads"] += pos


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
    stats = Counter()
    for k in range(6):
        for suffix in product((0, 1), repeat=k):
            tail = bytes(suffix)
            for rows in ([], [empty], [empty, empty]):
                assert list(scan(0, "zero", rows, stats, tail)) == rows
            for rows in fixtures:
                assert list(scan(1, "unary", rows, stats, tail)) == rows
            for left, right in product(fixtures, repeat=2):
                check_pair(left, right, tail, stats)
    assert stats["pair checks"] == 1008
    assert stats["right scans"] == stats["left rows"]
    assert stats["table markers"] == stats["table scans"]+stats["table rows"]
    assert stats["table scans"] == 3213 and stats["table rows"] == 5481
    assert stats["table reads"] == stats["table writes"] == 176148
    assert stats["table controls"] == 36288
    print("Child table scans with suffixes", stats)


if __name__ == "__main__":
    main()
