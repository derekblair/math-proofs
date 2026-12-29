"""Predict one frequency table per maximal gap on the empty input.

The fixed schedule precedes the division bit tests. It keeps those
intervals visible for comparison with their independent receipts.
No grouped calculation extends the individual observations.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256

from check_affine import W
from check_column_fringes import fringes
from check_div_receipts import coordinates
from check_gap_partition import cuts
from check_gap_replay import result as short_gaps
from check_issued_ranges import intervals, uncovered
from check_middle_cycles import MARGIN, records as cycles
from check_middle_gaps import prefix
from check_outside_gaps import outside
from check_paired_columns import divide, multiply
from check_paired_index import paired_index
from check_paired_scans import LOOKAHEAD, RADIUS
from check_scan_interiors import arithmetic


def boundary(c, i):
    """Whole boundary row, including the comparison's quotient push."""
    base = i*c.stride
    hist = Counter([c.word(base)])
    for scan in range(4 if c.div else 2):
        for z, n in arithmetic(c, i, scan, 0, c.w):
            hist[z] += n
        hist[c.word(base+(scan+1)*(c.w+1))] += 1
    assert hist.total() == c.stride
    return hist


def column(start, c, pos, cycle):
    """Join both strips to the first and last cuts in the middle cycle."""
    key, lo, hi, bands = cycle
    n = c.w-2*MARGIN
    assert key == start and lo == start+MARGIN*c.stride and hi == lo+n*c.stride
    left, right = fringes(c, MARGIN)
    whole = Counter([5])  # failed dispatch
    for i in (0, c.w-2, c.w-1):
        whole.update(boundary(c, i))

    def between(a, b):
        assert lo <= a < b <= hi
        first = prefix(bands, c.stride, n, a-lo)
        last = prefix(bands, c.stride, n, b-lo)
        assert first <= last
        return last-first

    cursor = lo
    for kind, a, b in cuts(start, c, pos):
        if kind == "padding":
            i, offset = divmod(a-start, c.stride)
            scan, first = divmod(offset-1, c.w+1)
            assert i in (0, c.w-2, c.w-1)
            (z, size), = arithmetic(c, i, scan, first, first+b-a)
            assert size == b-a
            words = Counter({z: size})
        else:
            x, y = max(a, lo), min(b, hi)
            if cursor != x:
                assert x-cursor in (LOOKAHEAD+1, 2*RADIUS+1)
                whole.update(between(cursor, x))
            words = between(x, y)
            if a < lo:
                assert kind == "between" and a == start+c.stride and cursor == lo
                words.update(left)
            if b > hi:
                assert kind == "between" and b == start+(c.w-2)*c.stride
                words.update(right)
            whole.update(words)
            cursor = y
        assert words.total() == b-a and min(words.values()) > 0
        assert words[c.word(a-start)] and words[c.word(b-start-1)]
        yield a, b, words
    expected = Counter()
    (divide if c.div else multiply)(expected, c.w, c.x, c.y)
    assert cursor == hi and whole.total() == c.steps and whole == expected


@lru_cache(maxsize=2)
def records(full):
    if not __debug__:
        raise RuntimeError("enable assertions")
    trace = paired_index(full)
    spans = [(0, 10774942793723948), *intervals(full),
             *((i, i+len(xs)) for i, xs in short_gaps(full))]
    gaps = list(uncovered(trace.steps, spans))
    inside = {}
    pos = W*W//3+W//5
    for (start, c), cycle in zip(trace.column_passes(), cycles(full), strict=True):
        for a, b, words in column(start, c, pos, cycle):
            assert (a, b) not in inside
            inside[a, b] = words
        pos += (4 if c.div else 2)*W*W
    other = [r for r in gaps if r not in inside]
    assert len(other) == (17546 if full else 3585)
    assert len(inside)+len(other) == len(gaps) == (73035 if full else 6836)
    for a, b, words in outside(full, other):
        assert (a, b) not in inside
        inside[a, b] = words
    for k in range(49):
        _, a, b, *_ = coordinates(k)
        assert inside[a, b] == {793: b-a}
    return tuple((a, b, tuple(sorted(inside[a, b].items()))) for a, b in gaps)


def predictions(full):
    for halt in ([False, True] if full else [False]):
        for a, b, bins in records(halt):
            body = ",".join(f"{z}*{n}" for z, n in bins)
            yield f"PairedFrequency {49 if halt else 2} {a} {b} {body}."


def summary(full, end):
    """Restrict predictions to the complement after the named first probes."""
    assert 0 <= end <= 49
    removed = {coordinates(k)[1:3] for k in range(end)}
    sizes, hist, const = Counter(), Counter(), Counter()
    for a, b, bins in records(full):
        if (a, b) in removed:
            assert bins == ((793, b-a),)
            removed.remove((a, b))
            continue
        sizes[len(bins)] += 1
        hist.update(dict(bins))
        if len(bins) == 1:
            const[bins[0][0]] += b-a
    assert not removed
    print("Terms", 49 if full else 2, "excluded probes", end, "gaps", sizes.total(),
          "missing", hist.total(), "constant gaps", sizes[1], "constant positions", const.total())
    print("Support sizes", sorted(sizes.items()))
    print("Constant positions by word", sorted(const.items()))
    print("All positions by word", sorted(hist.items()), flush=True)
    return sizes, hist, const


if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser()
    parser.add_argument("--end", type=int, default=0)
    args = parser.parse_args()
    for full in (False, True):
        summary(full, args.end)
        digest = sha256()
        for line in predictions(full):
            digest.update((line+"\n").encode())
        print("PairedFrequency SHA-256", digest.hexdigest(), flush=True)
    assert records(True)[:len(records(False))] == records(False)
