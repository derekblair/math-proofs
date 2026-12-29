"""Predict first word, last word and number of maximal runs in every gap.

Use the same schedule as PairedFrequency, before any native bit checks.
A run never continues across a gap boundary for purposes of this report.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256

from check_affine import W
from check_column_runs import slice_runs
from check_div_receipts import coordinates
from check_gap_frequencies import records as frequencies
from check_gap_partition import cuts
from check_middle_cycles import records as cycles
from check_middle_gaps import fragment
from check_outside_order import outside_order
from check_paired_index import paired_index
from check_word_runs import Runs, column_runs, literal


def cycle_slice(bands, stride, a, b):
    """Every band stays positive throughout the checked cycle."""
    assert 0 <= a < b
    i, j = a//stride, (b-1)//stride

    def part(lo, hi):
        runs = fragment(bands, stride, lo, hi)
        return Runs(hi-lo, len(runs), runs[0][0], runs[-1][0])

    if i == j:
        return part(a, b)
    row = literal([z for z, _, _ in bands])
    whole = Runs(stride, row.count, row.first, row.last).repeat(j-i-1)
    return part(a, (i+1)*stride) + whole + part(j*stride, b)


def column(start, c, pos, cycle):
    """Reassemble every pass, restoring observed windows between the gaps."""
    key, lo, hi, bands = cycle
    assert start == key and (lo-start) % c.stride == (hi-start) % c.stride == 0
    total = Runs()
    for kind, a, b in sorted(cuts(start, c, pos), key=lambda r: r[1]):
        total += slice_runs(c, total.steps, a-start)
        runs = slice_runs(c, a-start, b-start)
        if kind == "padding":
            assert runs.count == 1
        else:
            x, y = max(a, lo), min(b, hi)
            middle = cycle_slice(bands, c.stride, x-lo, y-lo)
            assert runs == (slice_runs(c, a-start, x-start) + middle +
                            slice_runs(c, y-start, b-start))
        total += runs
        yield a, b, runs
    total += slice_runs(c, total.steps, c.steps)
    assert total == column_runs(c)


@lru_cache(maxsize=2)
def records(full):
    if not __debug__:
        raise RuntimeError("enable assertions")
    tables = {(a, b): dict(bins) for a, b, bins in frequencies(full)}
    trace = paired_index(full)
    pos = W*W//3+W//5
    results = {}
    for (start, c), cycle in zip(trace.column_passes(), cycles(full), strict=True):
        for a, b, runs in column(start, c, pos, cycle):
            assert (a, b) not in results
            results[a, b] = runs
        pos += (4 if c.div else 2)*W*W

    other = [gap for gap in tables if gap not in results]
    assert len(other) == (17546 if full else 3585)
    for a, b, pieces in outside_order(full, other):
        runs, hist = Runs(), Counter()
        for z, w, n in pieces:
            runs += literal([z, w] if w else [z]).repeat(n)
            hist[z] += n
            if w:
                hist[w] += n
        assert hist == tables[a, b] and (a, b) not in results
        results[a, b] = runs
    assert results.keys() == tables.keys()
    for (a, b), bins in tables.items():
        runs = results[a, b]
        assert runs.steps == b-a and len(bins) <= runs.count <= runs.steps
        assert runs.first == trace.word(a) and runs.last == trace.word(b-1)
        assert runs.first in bins and runs.last in bins
        assert (runs.count == 1) == (len(bins) == 1)
        if len(bins) == 2:
            assert (runs.first == runs.last) == (runs.count % 2 == 1)
    return tuple((a, b, results[a, b]) for a, b in tables)


def predictions(full):
    for halt in ([False, True] if full else [False]):
        for a, b, r in records(halt):
            yield f"PairedGapRuns {49 if halt else 2} {a} {b} {r.count} {r.first} {r.last}."


def summary(full, end):
    """Condition the summary on bit tests of the given initial probes."""
    assert 0 <= end <= 49
    removed = {coordinates(k)[1:3] for k in range(end)}
    groups, steps = Counter(), Counter()
    total = 0
    for (a, b, r), (x, y, bins) in zip(records(full), frequencies(full), strict=True):
        assert (a, b) == (x, y)
        if (a, b) in removed:
            assert r == Runs(b-a, 1, 793, 793)
            removed.remove((a, b))
            continue
        if r.count == 1:
            kind = "constant"
        elif r.count == 2:
            kind = "two runs"
        elif len(bins) == 2 and r.count == b-a:
            kind = "alternating"
        else:
            kind = "other"
        groups[kind] += 1
        steps[kind] += r.steps
        total += r.count
    assert not removed and groups.total() == len(records(full))-end
    print("Terms", 49 if full else 2, "excluded probes", end, "gaps", groups.total(),
          "missing", steps.total(), "runs", total)
    for key in sorted(groups):
        print(key, groups[key], steps[key])
    return groups, steps, total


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
        print("PairedGapRuns SHA-256", digest.hexdigest(), flush=True)
    assert records(True)[:len(records(False))] == records(False)
