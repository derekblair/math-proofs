"""Partition the remaining individual gaps by location inside each pass.

Each proposed interval must be an entire maximal gap. Classified sample
gaps are covered by the grouped unit packets only. Revalidate all supplied
bit receipts before dropping any probe from the complement.
"""
from argparse import ArgumentParser
from bisect import bisect_right
from collections import Counter
from pathlib import Path

from check_affine import W
from check_div_receipts import audit, schedule, short_gaps
from check_issued_ranges import intervals, uncovered
from check_last_rows import significant
from check_paired_index import paired_index
from check_paired_scans import LOOKAHEAD, RADIUS
from check_unit_packets import verify


def cuts(start, c, first):
    """Classify all internal holes before any division bit tests."""
    w = c.w
    scans = 4 if c.div else 2
    for row in (0, w-2, w-1):
        low = significant(c.y)
        if row:
            acc = (c.x >> (w-row)) * (1 if c.div else c.y)
            low = max(low, significant(acc))+4
        else:
            low = ((low+1027)//1024)*1024
        for scan in range(scans):
            base = start + row*c.stride + 1 + scan*(w+1)
            left, right = (4, w-low) if scan%2 else (low, w-4)
            yield "padding", base+left, base+right
    prev = start+c.stride
    for p in range(scans):
        pos = first+p*w*w
        i, offset = divmod(pos-start, c.stride)
        scan = (offset-1)//(w+1)
        fail = start+i*c.stride+(scan+1)*(w+1)
        assert 0 < i < w-2 and 0 <= scan < scans
        yield "between", prev, pos-LOOKAHEAD
        yield "interior", pos+1, fail-RADIUS
        prev = fail+RADIUS+1
    yield "between", prev, start+(w-2)*c.stride


def prefix(items, n):
    """Frequencies before a cut, including the fragment of its last row."""
    counts = Counter()
    for reps, bands in items:
        length = sum(a for _, a, _ in bands)
        whole = min(reps, n//length)
        n -= whole*length
        for z, a, d in bands:
            assert not d
            counts[z] += whole*a
            if whole < reps:
                count = min(n, a)
                counts[z] += count
                n -= count
    assert not n
    return counts


def partition(full, end):
    assert 0 <= end <= 49
    trace = paired_index(full)
    spans = [(0, 10774942793723948), *intervals(full),
             *((i, i+len(words)) for i, words in short_gaps(full))]
    filled = {(a, b) for _, a, b, *_ in list(schedule(full))[:end]}
    assert len(filled) == end
    gaps = list(uncovered(trace.steps, [*spans, *filled]))
    passes = list(trace.column_passes())
    starts = [a for a, _ in passes]
    groups, samples, hist = {}, set(), Counter()
    pos = W*W//3 + W//5
    for k, (start, c) in enumerate(passes):
        assert c.w == W and start <= pos < start+c.steps
        if k < 49:
            items = verify(c)
        for name, a, b in cuts(start, c, pos):
            assert start < a < b < start+c.steps
            if (a, b) in filled:
                assert name == "interior" and k < end
                filled.remove((a, b))
                continue
            assert (a, b) not in groups
            groups[a, b] = name
            if k < 49:
                samples.add((a, b))
                counts = prefix(items, b-start) - prefix(items, a-start)
                assert counts.total() == b-a
                hist.update(counts)
                for t in (a, b-1):
                    assert prefix(items, t+1-start) - prefix(items, t-start) == {trace.word(t): 1}
        pos += (4 if c.div else 2)*W*W
    assert not filled and pos >= trace.steps
    for a, b in gaps:
        if (a, b) in groups:
            continue
        # A residual gap must be disjoint from *every* column pass.
        i = bisect_right(starts, a)
        assert not i or starts[i-1]+passes[i-1][1].steps <= a
        assert i == len(starts) or b <= starts[i]
        groups[a, b] = "outside"
    assert sorted(groups) == gaps
    assert len(samples) == 49*21-end and sum(b-a for a, b in samples) == hist.total()
    sizes = Counter()
    for (a, b), name in groups.items():
        sizes[name] += b-a
    return Counter(groups.values()), sizes, len(samples), hist


def report(lines, end, parts=32):
    audit(lines, end, parts)
    for full in (False, True):
        groups, sizes, count, words = partition(full, end)
        print("Terms", 49 if full else 2, "gaps", groups.total(), "missing", sizes.total())
        for key in sorted(groups):
            print(key, groups[key], sizes[key])
        print("Sample subset", count, words.total(), sorted(words.items()), flush=True)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("logs", nargs="+", type=Path)
    parser.add_argument("--end", type=int, required=True)
    parser.add_argument("--parts", type=int, default=32)
    args = parser.parse_args()
    report([line for f in args.logs for line in f.read_text().splitlines()], args.end, args.parts)
