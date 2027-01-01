"""Check the complete ordered gap between each probe and its final window.

Compute the words twice. Split the signed arithmetic formula wherever a
digit could change. Separately run the column code on six reconstructed
tapes. Both calculations are grouped and give no individual coverage.
"""
from collections import Counter
from functools import lru_cache

from check_affine import START, W, band
from check_affine_focus import seek
from check_div_receipts import coordinates
from check_paired_index import paired_index
from check_paired_scans import RADIUS
from check_scan_replay import row_start


def append(runs, z, n):
    assert n > 0
    if runs and runs[-1][0] == z:
        n += runs.pop()[1]
    runs.append((z, n))


def arithmetic(c, i, scan, first, stop):
    """Partition little-endian bit indices before reversing a rewind.

    Within each piece the operand, incoming accumulator and outgoing
    accumulator are constant bitwise. A negative factor contributes a
    second summand starting at the prefix length, where the carry or
    borrow from below must be included.
    """
    assert 0 <= i < c.w and 0 <= scan < (4 if c.div else 2)
    assert 0 <= first < stop <= c.w
    back = scan % 2
    lo, hi = (c.w-stop, c.w-first) if back else (first, stop)
    cuts = {lo, hi}

    def changes(value, start=0, end=c.w):
        # Bit j of this finite nonnegative mask marks a change at j+1.
        mask = value ^ (value >> 1)
        while mask:
            bit = mask & -mask
            j = start + bit.bit_length()
            if j >= min(hi, end):
                break
            if lo < j:
                cuts.add(j)
            mask -= bit

    changes(c.y)
    for size in (i, i+1):
        prefix = c.x >> (c.w-size)
        if c.div:
            assert c.x >= 0 and c.y > 0
            changes(prefix % c.y)
        elif c.x >= 0:
            changes(prefix*c.y)
        else:
            low = prefix*c.y
            changes(low, end=size)
            if lo < size < hi:
                cuts.add(size)
            changes((low >> size)+c.y, start=size)
    runs = []
    base = i*c.stride + 1 + scan*(c.w+1)
    order = sorted(cuts, reverse=bool(back))
    for a, b in zip(order, order[1:]):
        pos = base + (c.w-a if back else a)
        n = abs(b-a)
        z = c.word(pos)
        assert z is not None and z == c.word(pos+n-1)
        append(runs, z, n)
    assert sum(n for _, n in runs) == stop-first
    return tuple(runs)


def replay(c, i, scan, first, stop):
    """Read live source runs, repeating only on a return to the same PC."""
    entry, initial, _ = band(c.div, START, row_start(c, i), 0, dense=True)
    skip = scan*(c.w+1)
    pc, s, spare = seek(c.div, entry, initial, skip+first)
    assert not spare
    left, runs = stop-first, []
    while left:
        target, t, (z, n, _) = band(c.div, pc, s, 0, dense=False)
        assert n == 1 or target == pc
        if n > left:
            target, t, spare = seek(c.div, pc, s, left)
            assert target == pc and not spare
            n = left
        append(runs, z, n)
        left -= n
        pc, s = target, t
    assert (pc, s, 0) == seek(c.div, entry, initial, skip+stop)
    return tuple(runs)


@lru_cache(maxsize=2)
def records(full):
    if not __debug__:
        raise RuntimeError("enable assertions")
    trace = paired_index(full)
    result = []
    pos = W*W//3+W//5
    for start, c in trace.column_passes():
        phases = []
        assert c.w == W
        while pos < start+c.steps:
            p = len(result)
            i, offset = divmod(pos-start, c.stride)
            scan, col = divmod(offset-1, W+1)
            phases.append(scan)
            lo, hi = pos+1, pos+W-col-RADIUS
            assert 0 < i < W-2 and start <= pos < lo < hi
            runs = arithmetic(c, i, scan, col+1, W-RADIUS)
            assert replay(c, i, scan, col+1, W-RADIUS) == runs, p
            if p < 196:
                k, a, b, entry, row, phase = coordinates(p//4)
                assert c.div and c.x == c.y == 1 and start == entry
                assert runs == ((793, hi-lo),)
                if p % 4 == 0:
                    assert (a, b, row, phase) == (lo, hi, i, scan)
            result.append((lo, hi, runs))
            pos += W*W
        assert sorted(phases) == list(range(4 if c.div else 2))
    assert len(result) == (10098 if full else 600)
    assert sum(b-a for a, b, _ in result[:196]) == 251145639389494206
    return tuple(result)


def predictions(full):
    for p, (a, b, runs) in enumerate(records(full)):
        words = ",".join(f"{z}*{n}" for z, n in runs)
        yield f"PairedInterior {p} {a} {b} {words}."


def summary(full):
    """Classify, but do not alter, the previous individual complement."""
    from check_gap_replay import result as short_gaps
    from check_issued_ranges import intervals, uncovered
    data = records(full)
    limit = paired_index(full).steps
    old = [(0, 10774942793723948), *intervals(full),
           *((i, i+len(words)) for i, words in short_gaps(full))]
    gaps = list(uncovered(limit, old))
    spans = {(a, b) for a, b, _ in data}
    assert len(spans) == len(data) and spans.issubset(gaps)
    assert list(uncovered(limit, [*old, *spans])) == [g for g in gaps if g not in spans]
    lengths = Counter(len(r) for _, _, r in data)
    return (len(data), sum(b-a for a, b, _ in data), lengths[1],
            sum(k*v for k, v in lengths.items()), max(lengths))


if __name__ == "__main__":
    for full in (False, True):
        print("Terms, intervals, positions, constant, runs, longest run list",
              49 if full else 2, *summary(full), flush=True)
    assert records(True)[:600] == records(False)
