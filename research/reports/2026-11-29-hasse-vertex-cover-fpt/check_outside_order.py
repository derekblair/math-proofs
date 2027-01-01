"""Compare the entire action sequence in gaps outside arithmetic passes.

A piece (z, w, n) denotes n copies of [z, w] when w is positive and
n copies of [z] otherwise. The comparison does not expand long pieces
and gives no additional individual observations.
"""
from bisect import bisect_right

from check_outside_gaps import GapCounts, outside
from check_paired_index import Index, Indexed


def indexed_match(trace, lo, hi, pieces):
    """Check the expansion against [lo, hi), independent of the segmentation."""
    if not 0 <= lo <= hi <= trace.steps:
        return False
    i = bisect_right(trace._ends, lo)
    pos = lo
    for z, w, n in pieces:
        if z <= 0 or w < 0 or n <= 0:
            return False
        pattern = (z, w or z)
        start, end = pos, pos+(2*n if w else n)
        if end > hi:
            return False
        while pos < end:
            base = trace._ends[i-1] if i else 0
            offset = trace._offsets[i-1] if i else 0
            last = i == len(trace._ends)
            limit = len(trace._short) if last else trace._offsets[i]
            split = base+limit-offset
            # The index stores short repetitions literally, even inside
            # a live alternating piece. Keep its phase across each cut.
            while pos < min(split, end):
                if trace._short[offset+pos-base] != pattern[(pos-start)%2]:
                    return False
                pos += 1
            if pos == end:
                break
            if last or not trace._first[i]:
                return False  # local width or column index
            stop = min(end, trace._ends[i])
            # Both sequences have period dividing two on this overlap.
            for j in range(pos, min(pos+2, stop)):
                if trace.word(j) != pattern[(j-start)%2]:
                    return False
            pos = stop
            if pos == trace._ends[i]:
                i += 1
    return pos == hi


class GapOrder(GapCounts):
    def __init__(self, trace, start, gaps):
        super().__init__(trace, start, gaps)
        self.words = []

    def _record(self, first, second, length):
        # The live sink has already rotated a pair for a cut on its body.
        if second:
            pairs, length = divmod(length, 2)
            if pairs:
                self.words.append((first, second, pairs))
        if length:
            self.words.append((first, 0, length))

    def _close(self, lo, hi):
        assert indexed_match(self.trace, lo, hi, self.words), (lo, hi)
        self.rows.append((lo, hi, tuple(self.words)))
        self.words.clear()


def outside_order(full, gaps):
    """Yield (lo, hi, pieces) from a fresh chronological tape traversal."""
    yield from outside(full, gaps, GapOrder)


def dense_check():
    """Check all nonempty slices across the index's short-run threshold."""
    from check_step_witness import Witness
    from check_width import primitive

    if not __debug__:
        raise RuntimeError("enable assertions")
    cases = steps = 0
    code = primitive("zeroWord", "pw", "base", "z")
    for width in (1, 16, 17, 24):
        ref = Witness([])
        ref.stacks["pw"] = [True]*width
        ref.run(code)
        state = {"pw": [(1, width)]}
        trace = Index()
        Indexed(state, trace).run(code)
        assert trace.steps == ref.clock
        for lo in range(ref.clock):
            for hi in range(lo+1, ref.clock+1):
                sink = GapOrder(trace, 0, [(lo, hi)])
                m = Indexed(state, sink)
                m.run(code)
                m.check()
                (a, b, pieces), = sink.finish()
                words = [v for z, w, n in pieces for _ in range(n) for v in (z, w) if v]
                assert (a, b) == (lo, hi) and words == ref.codes[lo:hi]
                cases += 1
                steps += hi-lo

    # Match through a literal cut, then swap two inner words while
    # preserving the endpoints, total length and both frequencies.
    n = 10**35
    trace = Index()
    trace.repeat(1, 39)
    trace.repeat(n, 8, 39)
    trace.repeat(1, 8)
    assert indexed_match(trace, 0, trace.steps, [(39, 8, n+1)])
    assert indexed_match(trace, 1, trace.steps-1, [(8, 39, n)])
    assert not indexed_match(trace, 0, trace.steps, [(39, 8, n-1), (8, 39, 1), (39, 8, 1)])
    assert not indexed_match(trace, 0, trace.steps, [(39, 8, n)])
    assert not indexed_match(trace, 0, trace.steps, [(39, 8, n+2)])
    return cases, steps


if __name__ == "__main__":
    print("Dense outside slices and positions", dense_check())
