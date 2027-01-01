"""Observe every occurrence of eleven action words from header to halt.

Positions count instructions from zero. Reissue selected runs one instruction
at a time. The other words may use grouped scans, arithmetic masks or width
families. Only postconditions use the predicted clocks and final answer.
"""
from collections import Counter
from functools import lru_cache
from itertools import groupby, islice

from check_affine import checkpoints, packed, row
from check_empty_clock import prices
from check_entry import entry_charges
from check_paired_columns import add_masks, deposit, multiply
from check_paired_focus import caller_tail, offsets, visits
from check_paired_front import front, runs
from check_paired_full import LiteralReconstruction, Paired, reconstruction
from check_paired_samples import program, sweep
from check_paired_tape import number


SELECTED = frozenset((9, 29, 128, 129, 164, 188, 189, 698, 699, 899, 4749))


def division_prefix(w, x, y):
    """Run all but the last dividend bit. Every proper prefix is below y."""
    assert 0 < x == y and x.bit_length() < w
    zeros = w-x.bit_length()
    hist = Counter({6: zeros, 28: w-1, 5: 3*(w-1)})
    bins = [0]*8
    add_masks(bins, w, y, 0, 0, 2*zeros)
    d = 0
    for i in reversed(range(1, w-zeros)):
        bit = (x >> i) & 1
        hist[6+bit] += 1
        z = 2*d+bit
        assert z < y
        add_masks(bins, w, y, d, d)
        add_masks(bins, w, y, d, z)
        d = z
    deposit(hist, bins)
    assert sum(hist.values()) == (w-1)*(4*w+5)
    return hist, (packed(x & 1, 1), packed(y, w), packed(d, w), (), (), packed(0, w-1))


class Events(Paired):
    single = SELECTED

    def __init__(self, state=None):
        super().__init__(state)
        self.clock = 0
        self.log = []
        self.words = None
        self.end = 0

    def begin(self, length=19):
        assert self.words is None
        self.words = []
        self.end = self.clock+length
        return self.clock, self.words

    def observe(self, pos, word, copies):
        if word in self.single:
            assert copies == 1
            assert not self.log or self.log[-1][0] < pos
            self.log.append((pos, word))

    def emit(self, z, n=1):
        if self.words is not None:
            assert n == 1
            self.words.append(z)
            if self.clock+1 == self.end:
                self.words = None
        self.observe(self.clock, z, n)
        self.clock += n
        super().emit(z, n)

    def selected(self, tree):
        """Preview a proposed repeated instruction with disjoint stack accesses."""
        z, b = 1, None
        while tree[0] != ".jump":
            if tree[0] == ".take":
                b = self.top(tree[1])
                z = 5*z + (0 if b is None else 1+b)
                tree = tree[2][b]
            else:
                assert tree[0] == ".put"
                z = 5*z + 3 + (b if tree[2] == "b" else tree[2])
                tree = tree[3]
        return z in self.single

    def can_pair(self, test, step):
        # Grouping n tests and then n bodies would move a hit. In that
        # case run the loop normally, alternating test and body.
        return self.words is None and not (self.selected(test) or self.selected(step))

    def issue(self, tree, n=1):
        if n > 1 and self.words is not None:
            count = min(n, self.end-self.clock)
            nxt = super().issue(tree)
            for _ in range(count-1):
                assert super().issue(tree) == nxt
            if n > count:
                assert self.issue(tree, n-count) == nxt
            return nxt
        if n == 1 or not self.selected(tree):
            return super().issue(tree, n)
        nxt = super().issue(tree)
        for _ in range(n-1):
            assert super().issue(tree) == nxt
        return nxt

    def grouped(self, hist):
        assert self.words is None
        assert all(n > 0 and z not in self.single for z, n in hist.items())
        self.hist.update(hist)
        self.clock += sum(hist.values())

    def columns(self, div, w, x, y):
        if not div:
            hist = Counter()
            result = multiply(hist, w, x, y)
            self.grouped(hist)
            return None, result
        hist, s = division_prefix(w, x, y)
        self.grouped(hist)
        # Execute the final comparison, both rewinds and the subtraction.
        # The empty read and quotient push form a single instruction.
        before = self.hist[29]
        for _ in range(2):  # last factor bit, then failed dispatch
            s, bands = row(True, s)
            for z, n, slope in bands:
                assert slope == 0
                self.emit(z, n)
        assert self.hist[29] == before+1
        assert s == ((), packed(y, w), packed(0, w), (), (), packed(1, w))
        q, rem = (number([(b, n) for b, n, _ in s[k]]) for k in (5, 2))
        return q, rem

    def check(self, length):
        assert self.clock == length == sum(self.hist.values())
        assert self.log and 0 <= self.log[0][0] <= self.log[-1][0] < length
        assert Counter(z for _, z in self.log) == {z: n for z, n in self.hist.items() if z in self.single}


def literal_rows(offset, codes):
    """Run lengths are only an output format. Split after 1,024 literal steps."""
    for i in range(0, len(codes), 1024):
        words = ",".join(f"{z}*{sum(1 for _ in group)}" for z, group in groupby(codes[i:i+1024]))
        yield f"PairedLiteral {offset+i} {words}."


@lru_cache(maxsize=2)
def observation(full: bool):
    """One run with selected events and complete ranges on the same clock."""
    if not __debug__:
        raise RuntimeError("enable assertions")
    m = Events()
    entry, _, scale = entry_charges(0)
    codes = []

    def observe(pos, word, copies):
        if pos < entry+scale:
            assert pos == len(codes) and copies == 1
            codes.append(word)
        m.observe(pos, word, copies)

    hist, state, finish = front(observe)
    assert len(codes) == entry+scale == 1092163
    lines = list(literal_rows(0, codes))
    m.hist = hist
    m.s.update(state)
    m.clock = sum(hist.values())
    mask, reader = m.begin(5494)
    sweep(m)
    assert len(reader) == 5494 and reader[-2:] == [39, 8]
    lines.extend(literal_rows(mask, reader))
    records, prefix = checkpoints()
    m.check(records[1])
    expected = offsets(m.clock, m.size("cnt"), m.size("pw"))
    rows = zip(visits(m), expected, strict=True)
    windows = []
    for (pos, words), tick in rows if full else islice(rows, 3):
        assert pos == tick and len(words) == 19
        windows.append((pos, tuple(words)))
    spans = [(0, len(codes)), (mask, len(reader))] + [(pos, len(ws)) for pos, ws in windows]
    if full:
        tail = caller_tail(m.s, finish)
        assert len(tail) == 94
        lines.extend(literal_rows(m.clock, tail))
        spans.append((m.clock, len(tail)))
        for word in tail:
            m.emit(word)
        m.check(prices(0)[0])
        assert {z for z, n in m.hist.items() if n < 100000} == SELECTED
    else:
        m.check(prefix[1])
    return tuple(m.log), tuple(lines), tuple(windows), tuple(spans)


def trace(full: bool):
    return observation(full)[:2]


def coverage(full: bool):
    """Union of directly logged ranges and individual events, counting overlaps once."""
    log, _, _, spans = observation(full)
    assert all(a+n <= b for (a, n), (b, _) in zip(spans, spans[1:]))
    steps = sum(n for _, n in spans)
    overlap = sum(1 for pos, _ in log if any(a <= pos < a+n for a, n in spans))
    return steps, overlap, steps+len(log)-overlap


def events(full: bool):
    return trace(full)[0]


def event_rows(full: bool):
    """Restart the position at each line and the line at each comparison stop."""
    xs = events(full)
    ends = [r[1] for r in checkpoints()]
    if full:
        ends.append(prices(0)[0])
    start = 0
    for end in ends:
        i = start
        while i < len(xs) and xs[i][0] < end:
            i += 1
        for j in range(start, i, 64):
            prev = 0
            words = []
            for pos, z in xs[j:min(i, j+64)]:
                words.append(f"{pos-prev}/{z}")
                prev = pos
            yield f"PairedEvents {j} {','.join(words)}."
        start = i
    assert start == len(xs)


def dense_check():
    hits = steps = 0
    for w, mask in [(4, "1"), (16, "1111"), (24, "110111"), (49, "11111111")]:
        literal = LiteralReconstruction([])
        literal.stacks.update(mask=[b == "1" for b in mask], grid=[True]*len(mask), pw=[True]*w)
        literal.stacks[".work.wd"] = [True]*2
        m = Events({k: runs(bits) for k, bits in literal.contents().items()})
        literal.run(program())
        sweep(m)
        literal.run(reconstruction())
        m.run(reconstruction())
        m.check(literal.clock)
        assert m.log == [(j, z) for j, z in enumerate(literal.codes) if z in SELECTED]
        assert m.hist == Counter(literal.codes)
        assert {k: t for k, t in m.s.items() if t} == {
            k: runs(bits) for k, bits in literal.contents().items()}
        hits += len(m.log)
        steps += literal.clock
    return hits, steps


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print("Small selected and total instructions", dense_check())
    prefix, full = events(False), events(True)
    assert prefix == full[:len(prefix)]
    for label, log in (("Two terms", prefix), ("Halt", full)):
        print(label, len(log), log[0], log[-1], Counter(z for _, z in log))
        print("Range steps, overlap, distinct positions", coverage(label == "Halt"))
