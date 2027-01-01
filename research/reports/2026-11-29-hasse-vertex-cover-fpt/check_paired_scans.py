"""Cross-check live arithmetic windows against the full positional index.

The progression uses only the word width. Determine coverage afterwards
from the actual operands and dispatch clocks of the indexed run. A pass
must have one probe of each scan type, potentially on different rows.
"""
from collections import Counter
from functools import lru_cache
from itertools import groupby

from check_affine import W
from check_paired_index import paired_index
from check_scan_replay import replay

APPROACH = 256
LOOKAHEAD = 4096
LEAD = LOOKAHEAD - APPROACH
RADIUS = 4096


@lru_cache(maxsize=2)
def _records(full):
    if not __debug__:
        raise RuntimeError("enable assertions")
    trace = paired_index(full)
    period = W*W
    pos = period//3+W//5
    rows, boundaries = [], []
    passes = Counter()
    for start, c in trace.column_passes():
        assert c.w == W and start <= pos
        scans = []
        while pos < start+c.steps:
            i, offset = divmod(pos-start, c.stride)
            scan, col = divmod(offset-1, W+1)
            end = pos+W-col
            assert i < W and offset > 0 and LOOKAHEAD <= col <= W-9
            assert pos < end-RADIUS and end+RADIUS < pos+period-LOOKAHEAD
            assert start+c.stride <= end-RADIUS < end+RADIUS < start+(W-2)*c.stride
            z, window = replay(c, pos-start, lookahead=LOOKAHEAD, interior=True,
                               approach=APPROACH, lead=LEAD, radius=RADIUS)
            words = window[RADIUS-8:RADIUS+9]
            assert z == trace.word(pos)
            assert words == [trace.word(j) for j in range(end-8, end+9)]
            assert words[8] == (28 if c.div and scan == 0 else 5)
            rows.append((pos, "FR"[scan % 2], z, end, start, i, scan, tuple(words)))
            runs = ",".join(f"{v}*{sum(1 for _ in g)}" for v, g in groupby(window))
            boundaries.append(f"PairedBoundary {end} {RADIUS} {runs}.")
            scans.append(scan)
            pos += period
        assert sorted(scans) == list(range(4 if c.div else 2))
        passes[c.div] += 1
    assert passes == {False: 4949 if full else 202, True: 50 if full else 49}
    assert pos >= trace.steps and len(rows) == (10098 if full else 600)
    return tuple(rows), tuple(boundaries)


def observations(full):
    return _records(full)[0]


def boundaries(full):
    return _records(full)[1]


def boundary_coverage(full):
    """Count only the two wings outside the old 17-step window.

    _records checks every interval against the first, penultimate and
    last rows, and the next approach. Check absolute events separately.
    """
    from bisect import bisect_left
    from check_paired_events import observation
    events, _, _, spans = observation(full)
    previous = -1
    total = 0
    for pos, _, _, end, *_ in observations(full):
        a, b = end-RADIUS, end+RADIUS+1
        assert previous <= pos-LOOKAHEAD < pos < a
        assert all(b <= offset or offset+n <= a for offset, n in spans)
        assert bisect_left(events, (a,)) == bisect_left(events, (b,))
        total += b-a-17
        previous = b
    return total


def predictions(full):
    for pos, direction, z, end, start, i, scan, words in observations(full):
        yield f"PairedScan {pos} {direction} {z} {end} {start} {i} {scan} {','.join(map(str, words))}."


def approaches(full):
    """One individually checked stretch immediately before each probe."""
    for pos, _, z, *_ in observations(full):
        yield f"PairedApproach {pos-APPROACH} {APPROACH} {z} {pos}."


def leads(full):
    for pos, _, z, *_ in observations(full):
        yield f"PairedLead {pos-LOOKAHEAD} {LEAD} {z} {pos-APPROACH}."


def lead_coverage(full):
    """Require each added interval to be wholly inside an intermediate
    arithmetic row and disjoint from all earlier individual checks.
    """
    from check_paired_events import SELECTED, observation
    _, _, _, spans = observation(full)
    passes = dict(paired_index(full).column_passes())
    counts = Counter()
    previous = -1
    for pos, _, z, end, start, i, *_ in observations(full):
        c = passes[start]
        a, b = pos-LOOKAHEAD, pos-APPROACH
        assert 0 < i < W-1 and start+i*c.stride < a < b < start+(i+1)*c.stride
        assert previous < a and b < pos < end-8
        assert all(b <= offset or offset+n <= a for offset, n in spans)
        counts[z] += b-a
        previous = end+8
    assert not SELECTED.intersection(counts)
    return counts


def approach_coverage(full):
    from check_paired_events import SELECTED, observation
    from check_last_rows import rows
    _, _, _, spans = observation(full)
    last_rows = {int(line.split()[1]): int(line.split()[2]) for line, _, _ in rows(full)}
    counts = Counter()
    previous = -1
    for pos, _, z, end, start, *_ in observations(full):
        a = pos-APPROACH
        assert previous < a and start <= a < pos < end-8 < last_rows[start]
        assert all(pos <= offset or offset+n <= a for offset, n in spans)
        counts[z] += APPROACH
        previous = end+8
    assert not SELECTED.intersection(counts)
    return counts


def coverage(full):
    """Rule out overlap with the older literal ranges and selected events."""
    from check_paired_events import SELECTED, observation
    _, _, _, spans = observation(full)
    counts = Counter()
    previous = -1
    for pos, _, z, end, _, _, _, words in observations(full):
        assert previous < pos < end-8
        assert all(end+8 < a or a+n <= pos for a, n in spans)
        counts[z] += 1
        counts.update(words)
        previous = end+8
    assert not SELECTED.intersection(counts)
    return counts


if __name__ == "__main__":
    for full in (False, True):
        counts = coverage(full)
        print("New positions before approaches", sum(lead_coverage(full).values()), flush=True)
        print("Additional instructions before probes", sum(approach_coverage(full).values()), flush=True)
        print("Halt" if full else "Two terms", len(observations(full)), "scans,",
              sum(counts.values()), "additional positions", counts, flush=True)
    assert observations(True)[:600] == observations(False)
