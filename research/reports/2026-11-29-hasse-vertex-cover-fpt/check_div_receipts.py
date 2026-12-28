"""Check ordered per-slice logs and reconcile them with earlier coverage.

The logs document bit tests, not scalar instruction dispatch. This audit
can reject an inconsistent log. It cannot establish that a process ran.
"""
from argparse import ArgumentParser
from pathlib import Path

from check_affine import W
from check_div_gaps import record, schedule, slices
from check_gap_replay import result as short_gaps
from check_issued_ranges import intervals, uncovered
from check_paired_index import paired_index


def coordinates(k):
    """Independent address formulas, also used by the Lean schedule."""
    assert 0 <= k < 49
    u, v = divmod(k, 2)
    first = 2233290473914583023
    entry = first + k*(4*W*W+69*W+77) + (18*W+27)*(49*k-k*(k-1)//2)
    row = 194140082857884 - 480*u + 9*u*u - v*(237-9*u)
    scan = 3*(1-v)
    n = 407724930142686 + 429*u - 9*u*u + v*(213-9*u) - k
    probe = W*W//3 + W//5 + 4*k*W*W
    lo = probe+1
    hi = entry + row*(4*W+5) + (scan+1)*(W+1) - 4096
    assert hi-lo == n
    return k, lo, hi, entry, row, scan


def predictions():
    for k in range(49):
        _, lo, hi, entry, row, scan = coordinates(k)
        yield f"PairedDivGap {k} {lo} {hi} {entry} {row} {scan} 793."


def validate(plan, records, parts):
    records = iter(records)
    pages = vectors = tail = 0
    spans = []
    for key, _, want in slices(plan, parts):
        k, j, left, right = key
        assert next(records, None) == record(key, want), (k, j)
        assert want[0] == right-left > 0
        if j:
            assert spans[-1][1] == left
        spans.append((left, right))
        p, r = divmod(right-left, 8192)
        v, b = divmod(r, 256)
        pages += p
        vectors += v
        tail += b
    assert next(records, None) is None
    assert sum(b-a for a, b in spans) == pages*8192 + vectors*256 + tail
    return spans, (pages, vectors, tail)


def union(full, plan, spans):
    limit = paired_index(full).steps
    # The continuous prefix through the tranche 82 scalar continuation
    # includes the mask. Rebuild every independent later interval.
    old = [(0, 10774942793723948), *intervals(full),
           *((i, i+len(words)) for i, words in short_gaps(full))]
    before = list(uncovered(limit, old))
    count = limit-sum(b-a for a, b in before)
    assert (count, len(before)) == ((10774942933272340, 73035) if full else
                                   (10774942801809565, 6836))
    selected = {(a, b) for _, a, b, *_ in plan}
    assert len(selected) == len(plan) and selected.issubset(before)
    after = list(uncovered(limit, [*old, *spans]))
    assert after == [gap for gap in before if gap not in selected]
    added = sum(b-a for a, b in spans)
    missing = sum(b-a for a, b in after)
    assert count + added + missing == limit
    return added, count+added, missing, len(after), after[0]


def audit(lines, end, parts=32):
    if not __debug__:
        raise RuntimeError("enable assertions")
    assert 0 < end <= 49
    for full in (False, True):
        plan = list(schedule(full))
        assert [(k, lo, hi, a, i, s) for k, lo, hi, a, c, i, s in plan] == [
            coordinates(k) for k in range(49)]
        spans, lanes = validate(plan[:end], lines, parts)
        print("Terms", 49 if full else 2, "slices", len(spans),
              "page pairs, vector pairs, bit pairs", lanes,
              "added, distinct, missing, gaps, first gap", union(full, plan[:end], spans),
              flush=True)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("logs", nargs="+", type=Path)
    parser.add_argument("--end", type=int, required=True)
    parser.add_argument("--parts", type=int, default=32)
    args = parser.parse_args()
    audit([line for path in args.logs for line in path.read_text().splitlines()], args.end, args.parts)
