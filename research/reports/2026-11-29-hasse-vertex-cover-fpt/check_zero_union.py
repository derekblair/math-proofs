"""Reconcile both zeroWord logs against a probe-only restart.

The first log covers [START, START+2*pairs). The second starts at
ORIGIN and ends at the recorded cut. Either log can be partial.
Check both digests of the unchanged restart and hash the resulting
ordered gaps at each stop, without overwriting the probe stream.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path

from check_outside_order import indexed_match
from check_paired_index import paired_index
from check_probe_resume import BASES
from check_zero_finish import ORIGIN, boundary, receipts, route
from check_zero_pairs import LEFT, RIGHT, START, W, entry, receipts as pair_receipts


def outside(a, b, pieces):
    assert a < b and sum((1+bool(y))*n for _, y, n in pieces) == b-a
    body = " ".join(f"P{x},{y},{n}" for x,y,n in pieces)
    return f"{a} {b} outside {body}\n".encode("ascii")


def split_first(line, pairs, stop, traces):
    assert 0 < pairs <= LEFT and ORIGIN < stop <= RIGHT
    end = START+2*pairs
    all_pieces = [(39,8,LEFT)]
    suffix = []
    for span in route(W):
        x, y = span.words[0], span.words[-1] if len(span.words) == 2 else 0
        all_pieces.append((x,y,span.count))
        if span.end > stop:
            remaining = span.count-span.offset(max(stop, span.start))
            suffix.append((x,y,remaining))
        elif span.phase not in (1,3,5):
            assert boundary(span) == span.heights(1)
    assert line == outside(START, RIGHT, all_pieces)
    for trace in traces:
        assert indexed_match(trace, START, RIGHT, all_pieces)
        assert indexed_match(trace, stop, RIGHT, suffix)
        assert trace.word(RIGHT) == 9
    if end < ORIGIN:
        yield outside(end, ORIGIN, [(39,8,LEFT-pairs)])
    if stop < RIGHT:
        yield outside(stop, RIGHT, suffix)


def bounds(line):
    assert line.endswith(b"\n")
    a, b, *_ = line.split(b" ", 2)
    return int(a), int(b)


def reconcile(lines, expected, pairs, stop, traces):
    """The entire interval at the first line can disappear, or split."""
    old, new = sha256(), sha256()
    old_end = new_end = -1
    missing = left = gaps = 0
    first = None
    added = 2*pairs + stop-ORIGIN
    stops = []
    for i, line in enumerate(lines, 1):
        a, b = bounds(line)
        assert old_end < a < b
        if i == 2:
            assert a == RIGHT+1
        old_end = b
        missing += b-a
        old.update(line)
        kept = list(split_first(line, pairs, stop, traces)) if i == 1 else [line]
        for row in kept:
            x, y = bounds(row)
            assert new_end < x < y and a <= x and y <= b
            if not first:
                first = x, y
            new_end = y
            left += y-x
            gaps += 1
            new.update(row)
        assert len(stops) < len(expected)
        n, count, digest = expected[len(stops)]
        if i == n:
            limit = traces[len(stops)].steps
            assert old.hexdigest() == digest and b <= limit and limit-missing == count
            assert limit-left == count+added
            assert gaps == n-1+int(pairs < LEFT)+int(stop < RIGHT)
            stops.append((limit-left, gaps, new.hexdigest()))
    assert len(stops) == len(expected) == 2 and first
    return added, first, stops


def audit(stream, pair_log, finish_log, checkpoint, stop):
    entry()
    with pair_log.open("rb") as f:
        counts = pair_receipts(f, LEFT, partial=True)
    with finish_log.open("rb") as f:
        cut, units = receipts(f, W)
    assert cut == stop, (cut, stop)
    traces = [paired_index(full) for full in (False, True)]
    with stream.open("rb") as f:
        added, first, stops = reconcile(f, BASES[checkpoint], counts[0], cut, traces)
    print("First pairs, pages, vectors, bits", *counts)
    for i, name in ((1, "First restore"), (3, "Second pairs"), (5, "Second restore")):
        print(name, "units, pages, vectors, bits", *units[i])
    literal = sum(units[i][0] for i in (0,2,4,6,7))
    print("Literal positions", literal, "finish positions", cut-ORIGIN)
    print("Added to checkpoint", added, "first remaining gap", *first)
    for terms, (distinct, gaps, digest) in zip((2,49), stops, strict=True):
        print("Terms", terms, "distinct", distinct, "gaps", gaps, "SHA-256", digest)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = ArgumentParser()
    parser.add_argument("stream", type=Path)
    parser.add_argument("pair_log", type=Path)
    parser.add_argument("finish_log", type=Path)
    parser.add_argument("--checkpoint", type=int, choices=sorted(BASES), required=True)
    parser.add_argument("--stop", type=int, default=RIGHT)
    args = parser.parse_args()
    audit(args.stream, args.pair_log, args.finish_log, args.checkpoint, args.stop)
