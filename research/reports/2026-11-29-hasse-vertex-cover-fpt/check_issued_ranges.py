"""Audit distinct positions by taking a union, independent of tranche totals.

Use the dispatch index and arithmetic to reconstruct the requested
intervals. The execution checks separately require every word. Count
the gaps by sweeping endpoints, including all overlapping events.
"""
from collections import Counter
from functools import lru_cache

from check_affine import W
from check_last_rows import significant
from check_paired_events import observation
from check_paired_index import paired_index
from check_paired_scans import LOOKAHEAD, RADIUS


def arithmetic(base, div, low, last):
    """Absolute intervals on one row, separated by the grouped interiors."""
    yield base, base+1
    base += 1
    for _ in range(1+div):
        yield base, base+low
        yield base+W-4, base+W+5
        yield base+2*W+1-low, base+2*W+2
        base += 2*W+2
    if last:
        yield base, base+1


def intervals(full):
    trace = paired_index(full)
    events, _, _, spans = observation(full)
    for a, length in spans:
        yield a, a+length
    for i, _ in events:
        yield i, i+1
    pos = W*W//3 + W//5
    for start, c in trace.column_passes():
        assert start <= pos < start+c.steps and c.w == W
        low = significant(c.y)
        yield from arithmetic(start, c.div, ((low+1027)//1024)*1024, False)
        while pos < start+c.steps:
            yield pos-LOOKAHEAD, pos+1
            offset = (pos-start) % c.stride
            end = pos+W-((offset-1) % (W+1))
            yield end-RADIUS, end+RADIUS+1
            pos += W*W
        for remaining in (2, 1):
            accum = (c.x >> remaining)*(1 if c.div else c.y)
            size = max(low, significant(accum))+4
            yield from arithmetic(start+(W-remaining)*c.stride, c.div, size, remaining == 1)
    assert pos >= trace.steps


def uncovered(limit, spans):
    """Return the complementary intervals in order, without a word array."""
    changes = Counter()
    for a, b in spans:
        assert 0 <= a <= b <= limit
        if a == b:
            continue
        changes[a] += 1
        changes[b] -= 1
    changes[limit] += 0
    active = previous = 0
    for pos, delta in sorted(changes.items()):
        if not active and previous < pos:
            yield previous, pos
        active += delta
        previous = pos
        assert active >= 0
    assert active == 0


@lru_cache(maxsize=2)
def result(full):
    if not __debug__:
        raise RuntimeError("enable assertions")
    steps = paired_index(full).steps
    missing = gaps = 0
    first = last = None
    for a, b in uncovered(steps, intervals(full)):
        if first is None:
            first = a
        last = b-1
        missing += b-a
        gaps += 1
    return steps, steps-missing, missing, gaps, first, last


def predictions(full):
    for halt in ([False, True] if full else [False]):
        steps, count, missing, *_ = result(halt)
        yield (f"PairedCoverage terms {49 if halt else 2} steps {steps} "
               f"distinct {count} missing {missing}.")


if __name__ == "__main__":
    for halt in (False, True):
        print("Steps, distinct, missing, gaps, first and last missing", result(halt), flush=True)
