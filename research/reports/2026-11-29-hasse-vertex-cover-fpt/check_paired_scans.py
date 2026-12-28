"""Cross-check live arithmetic windows against the full positional index.

The progression uses only the word width. Determine coverage afterwards
from the actual operands and dispatch clocks of the indexed run. A pass
must have one probe of each scan type, potentially on different rows.
"""
from collections import Counter
from functools import lru_cache

from check_affine import W
from check_paired_index import paired_index
from check_scan_replay import replay

APPROACH = 256
LOOKAHEAD = 4096
LEAD = LOOKAHEAD - APPROACH


@lru_cache(maxsize=2)
def observations(full):
    if not __debug__:
        raise RuntimeError("enable assertions")
    trace = paired_index(full)
    period = W*W
    pos = period//3+W//5
    rows = []
    passes = Counter()
    for start, c in trace.column_passes():
        assert c.w == W and start <= pos
        scans = []
        while pos < start+c.steps:
            i, offset = divmod(pos-start, c.stride)
            scan, col = divmod(offset-1, W+1)
            end = pos+W-col
            assert i < W and offset > 0 and LOOKAHEAD <= col <= W-9
            assert end+8 < start+c.steps and end+8 < pos+period-LOOKAHEAD
            z, words = replay(c, pos-start, lookahead=LOOKAHEAD, interior=True,
                              approach=APPROACH, lead=LEAD)
            assert z == trace.word(pos)
            assert words == [trace.word(j) for j in range(end-8, end+9)]
            assert words[8] == (28 if c.div and scan == 0 else 5)
            rows.append((pos, "FR"[scan % 2], z, end, start, i, scan, tuple(words)))
            scans.append(scan)
            pos += period
        assert sorted(scans) == list(range(4 if c.div else 2))
        passes[c.div] += 1
    assert passes == {False: 4949 if full else 202, True: 50 if full else 49}
    assert pos >= trace.steps and len(rows) == (10098 if full else 600)
    return tuple(rows)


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
