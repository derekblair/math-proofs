"""Clip the pre-bit-test gaps against the checked middle cycles.

Use affine prefix sums for the frequency of every word in a fragment.
For each interior compare the complete run list with separate scan
replay. Never add the grouped intervals to the individual count.
"""
from collections import Counter
from hashlib import sha256

from check_affine import W, counts
from check_gap_partition import cuts, partition
from check_middle_cycles import MARGIN, predictions, records
from check_paired_index import paired_index
from check_paired_scans import LOOKAHEAD, RADIUS
from check_scan_interiors import append, records as interiors


def prefix(bands, stride, n, pos):
    """Exactly pos steps, including a possibly incomplete last row."""
    assert 0 <= pos <= n*stride
    i, offset = divmod(pos, stride)
    result = Counter()
    for z, a, d in bands:
        result[z] += i*a + i*(i-1)//2*d
        if offset:
            used = min(offset, a+i*d)
            assert used > 0
            result[z] += used
            offset -= used
    assert not offset and result.total() == pos
    return result


def fragment(bands, stride, start, end):
    """Maximal ordered runs on a nonempty slice within one row."""
    i, lo = divmod(start, stride)
    hi = end-i*stride
    assert lo < hi <= stride
    runs = []
    base = 0
    for z, a, d in bands:
        stop = base+a+i*d
        length = min(hi, stop)-max(lo, base)
        if length > 0:
            append(runs, z, length)
        base = stop
    assert base == stride and sum(n for _, n in runs) == end-start
    return tuple(runs)


def survey(full):
    if not __debug__:
        raise RuntimeError("enable assertions")
    # Validate that the earlier cuts really are the whole maximal gaps.
    groups, sizes, _, _ = partition(full, 0)
    stream = iter(interiors(full))
    trace = paired_index(full)
    pos = W*W//3+W//5
    hist, count, lengths, outside = Counter(), Counter(), Counter(), Counter()
    for (start, c), (key, lo, hi, bs) in zip(trace.column_passes(), records(full), strict=True):
        n = W-2*MARGIN
        assert key == start and hi-lo == c.stride*n
        total = counts([(n, bs)])
        assert total.total() == hi-lo
        parts = Counter()
        cursor = lo

        def tally(a, b):
            assert lo <= a < b <= hi
            left = prefix(bs, c.stride, n, a-lo)
            right = prefix(bs, c.stride, n, b-lo)
            assert left <= right
            return right-left

        for kind, left, right in cuts(start, c, pos):
            a, b = max(left, lo), min(right, hi)
            if a >= b:
                assert kind == "padding"
                continue
            if a > cursor:
                assert a-cursor in (LOOKAHEAD+1, 2*RADIUS+1)
                parts.update(tally(cursor, a))
            else:
                assert cursor == a
            cursor = b
            for t in (a, b-1):
                assert fragment(bs, c.stride, t-lo, t-lo+1) == ((trace.word(t), 1),)
            if kind == "interior":
                assert (a, b) == (left, right)
                assert next(stream) == (a, b, fragment(bs, c.stride, a-lo, b-lo))
            elif a != left or b != right:
                assert kind == "between" and (a != left) != (b != right)
                kind = "clipped"
                outside[kind] += (a-left)+(right-b)
            words = tally(a, b)
            parts.update(words)
            hist.update(words)
            count[kind] += 1
            lengths[kind] += b-a
        assert cursor == hi and parts == total
        pos += (4 if c.div else 2)*W*W
    assert next(stream, None) is None
    assert count["clipped"] == 2*len(records(full))
    assert count["between"]+count["clipped"] == groups["between"]
    assert lengths["between"]+lengths["clipped"]+outside.total() == sizes["between"]
    assert (count["interior"], lengths["interior"]) == (groups["interior"], sizes["interior"])
    assert lengths.total() == hist.total()
    spans = sum(b-a for _, a, b, _ in records(full))
    assert spans-lengths.total() == (LOOKAHEAD+2*RADIUS+2)*count["interior"]
    print("Terms", 49 if full else 2, "middle positions in pre-bit-test gaps", hist.total())
    for kind in sorted(count):
        print(kind, count[kind], lengths[kind])
    print("Between-gap positions outside cycles", outside.total())
    print("Frequencies", sorted(hist.items()))
    print("PairedMiddle SHA-256", sha256("".join(line+"\n" for line in predictions(full)).encode()).hexdigest(),
          flush=True)


if __name__ == "__main__":
    for full in (False, True):
        survey(full)
    assert records(True)[:251] == records(False)
