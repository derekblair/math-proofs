"""Grouped frequencies in gaps after width construction, outside column passes.

Count each interval twice. Slice the stored index at arbitrary positions,
then run the live tapes again with a counting sink instead of a second
index. Neither calculation adds any individual observations.
"""
from bisect import bisect_right
from collections import Counter

from check_paired_focus import caller_tail
from check_paired_front import front
from check_paired_full import reconstruction
from check_paired_index import Index, Indexed, paired_index
from check_paired_samples import sweep


def indexed(trace, lo, hi):
    """Read literal prefixes and periodic suffixes, rejecting local indices."""
    assert 0 <= lo <= hi <= trace.steps
    words = Counter()
    i = bisect_right(trace._ends, lo)
    pos = lo
    while pos < hi:
        base = trace._ends[i-1] if i else 0
        start = trace._offsets[i-1] if i else 0
        last = i == len(trace._ends)
        stop = len(trace._short) if last else trace._offsets[i]
        split = base+stop-start
        if pos < split:
            end = min(split, hi)
            words.update(trace._short[start+pos-base:start+end-base])
            pos = end
        if pos == hi:
            break
        assert not last and trace._first[i], (lo, hi, pos)
        end = min(trace._ends[i], hi)
        # The body occurs at odd offsets from the beginning of the pair run.
        second = trace._second[i]
        bodies = (end-split)//2 - (pos-split)//2 if second else 0
        if bodies:
            words[second] += bodies
        if end-pos > bodies:
            words[trace._first[i]] += end-pos-bodies
        i += 1
        pos = end
    assert words.total() == hi-lo
    return words


class GapCounts:
    """Receive the chronological runs of a fresh Indexed tape interpreter."""

    def __init__(self, trace, start, gaps):
        self.trace = trace
        self.steps = start
        self.column_keys = {}
        self.passes = trace.column_passes()
        self.pending = iter(gaps)
        self.gap = next(self.pending, None)
        self.words = Counter()
        self.rows = []
        assert self.gap is None or start <= self.gap[0]

    def local(self, part):
        assert next(self.passes) == (self.steps, part)
        self.steps += part.steps
        assert self.gap is None or self.steps <= self.gap[0]

    def _record(self, first, second, length):
        pairs = length//2 if second else 0
        self.words[first] += length-pairs
        if pairs:
            self.words[second] += pairs

    def _close(self, lo, hi):
        assert self.words == indexed(self.trace, lo, hi)
        self.rows.append((lo, hi, self.words))
        self.words = Counter()

    def repeat(self, n, a, b=0):
        # Indexed interleaves each successful test with its one-step body.
        # A gap can start on either one and can end inside the same run.
        stop = self.steps + (2*n if b else n)
        while self.gap is not None and self.gap[0] < stop:
            lo, hi = self.gap
            left, right = max(self.steps, lo), min(stop, hi)
            assert left < right
            first, second = (b, a) if b and (left-self.steps)%2 else (a, b)
            self._record(first, second, right-left)
            if left == lo:
                assert self.trace.word(lo) == first
            if right < hi:
                break
            assert self.trace.word(hi-1) == (second if second and (right-left)%2 == 0 else first)
            self._close(lo, hi)
            self.gap = next(self.pending, None)
            assert self.gap is None or hi <= self.gap[0]
        self.steps = stop

    def finish(self):
        assert self.steps == self.trace.steps and next(self.passes, None) is None
        assert self.gap is None and not self.words
        return self.rows


def outside(full, gaps, sink_type=GapCounts):
    """Traverse ordered, disjoint outside gaps, reporting frequencies by default."""
    if not __debug__:
        raise RuntimeError("enable assertions")
    hist, state, finish = front()
    sink = sink_type(paired_index(full), hist.total(), gaps)
    m = Indexed(state, sink)
    m.hist = hist
    sweep(m)
    if full:
        m.run(reconstruction())
        for z in caller_tail(m.s, finish):
            m.emit(z)
    else:
        seq, setup, (seq2, outer, _) = reconstruction()
        seq3, (loop, test, term), _ = outer
        assert seq == seq2 == seq3 == ".seq" and loop == ".loop"
        m.run(setup)
        for _ in range(2):
            assert m.issue(test)
            m.run(term)
    m.check()
    yield from sink.finish()


def dense_check():
    """Compare every nonempty slice of a zero-word program at short widths."""
    from check_step_witness import Witness
    from check_width import primitive

    cases = steps = 0
    code = primitive("zeroWord", "pw", "base", "z")
    for w in (1, 16, 17, 24):
        literal = Witness([])
        literal.stacks["pw"] = [True]*w
        literal.run(code)
        state = {"pw": [(1, w)]}
        trace = Index()
        Indexed(state, trace).run(code)
        assert trace.steps == literal.clock
        for i in range(trace.steps):
            for length in range(1, trace.steps-i+1):
                gaps = [(j, min(j+length, trace.steps)) for j in range(i, trace.steps, length+1)]
                sink = GapCounts(trace, 0, gaps)
                m = Indexed(state, sink)
                m.run(code)
                m.check()
                for lo, hi, words in sink.finish():
                    assert words == Counter(literal.codes[lo:hi])
                    cases += 1
                    steps += hi-lo
    return cases, steps
