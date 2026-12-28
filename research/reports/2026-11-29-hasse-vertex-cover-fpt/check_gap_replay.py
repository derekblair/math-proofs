"""Issue every instruction in every short gap left by the paired observations.

The complement decides *where* to observe. Neither the index nor the
previous observations supply an action word or an operand to the interpreter.
The long arithmetic passes and the rest of the unary width run stay grouped.
"""
from collections import Counter
from functools import lru_cache

from check_issued_ranges import intervals, result as previous, uncovered
from check_paired_focus import caller_tail
from check_paired_front import front, runs
from check_paired_full import LiteralReconstruction, Paired, reconstruction
from check_paired_index import paired_index
from check_paired_samples import sweep, unit
from check_step_witness import Witness
from check_width import primitive
from check_width_route import KEYS, Uniform

LIMIT = 1024


@lru_cache(None)
def ripple_code(x, y, save, subtract, carry):
    """The two-input zip in ripplePass. The empty left read exits to rewind."""
    left = {None: (".jump", None)}
    for a in (False, True):
        right = {None: (".halt",)}
        for b in (False, True):
            c, bit = divmod(a+(b ^ subtract)+carry, 2)
            right[b] = (".put", save, bool(bit), (".jump", c))
        left[a] = (".take", y, right)
    return ".take", x, left


class GapReplay(Paired):
    def __init__(self, state, clock, gaps):
        super().__init__(state)
        self.clock = clock
        self.pending = list(reversed(gaps))
        self.target = self.pending[-1][0] if self.pending else None
        self.rows = []
        self.words = []
        self.issuing = False

    def emit(self, z, n=1):
        if self.target is not None and self.clock+n > self.target:
            assert self.issuing and n == 1 and self.clock == self.target, (self.clock, n, z)
            a, b = self.pending[-1]
            self.words.append(z)
            self.target += 1
            if self.target == b:
                assert len(self.words) == b-a
                self.rows.append((a, tuple(self.words)))
                self.words.clear()
                self.pending.pop()
                self.target = self.pending[-1][0] if self.pending else None
        self.clock += n
        super().emit(z, n)

    def issue(self, tree, n=1):
        # Split a proposed constant run at each requested position. All
        # pieces of the run must keep the same control successor.
        stop = self.clock+n
        if self.target is None or stop <= self.target:
            return super().issue(tree, n)
        self.issuing = True
        assert self.clock <= self.target
        label = super().issue(tree, max(1, self.target-self.clock))
        while self.clock < stop:
            length = stop-self.clock
            if self.target is not None and self.target < stop:
                assert self.clock <= self.target
                length = max(1, self.target-self.clock)
            pc = super().issue(tree, length)
            assert label == pc
        self.issuing = False
        return label

    def can_pair(self, test, step):
        # A grouped pair issues all tests before all bodies. Fall back
        # to alternating them wherever the paired region meets a gap.
        n = self.s[test[1]][0][1]
        if step[0] == ".take":
            n = min(n, self.s[step[1]][0][1])
        return self.target is None or self.clock+2*n <= self.target

    def ripple(self, x, y, save, subtract):
        c = int(subtract)
        while self.s[x]:
            a, i = self.s[x][0]
            b, j = self.s[y][0]
            next_c = (a+(b ^ subtract)+c)//2
            n = min(i, j) if c == next_c else 1
            c = self.issue(ripple_code(x, y, save, subtract, c), n)
            assert c == next_c
        assert not self.s[y]
        exit_pc = self.issue(ripple_code(x, y, save, subtract, c))
        assert exit_pc is None

    def columns(self, div, w, x, y):
        # No requested short interval may be hidden inside a mask sum.
        assert self.clock == sum(self.hist.values())
        out = super().columns(div, w, x, y)
        self.clock = sum(self.hist.values())
        assert self.target is None or self.clock <= self.target
        return out

    def finish(self):
        assert not self.words and not self.pending and self.target is None
        assert self.clock == sum(self.hist.values())
        return tuple(self.rows)


def width_prefix(path, length):
    """Load the live entry heights once and thread the file across the gap."""
    m = Witness([])
    m.stacks = dict(zip(KEYS, map(Uniform, path.source(0)[1]), strict=True))
    for i in range(length):
        code, src, branch, dst = path.edge(i)
        assert tuple(m.stacks[k].count for k in KEYS) == src
        assert m.issue(code) is branch
        assert tuple(m.stacks[k].count for k in KEYS) == dst
    return tuple(m.codes)


@lru_cache(maxsize=2)
def result(full):
    if not __debug__:
        raise RuntimeError("enable assertions")
    trace = paired_index(full)
    gaps = [(a, b) for a, b in uncovered(trace.steps, intervals(full)) if b-a <= LIMIT]
    (a, b), *rest = gaps
    paths = []
    hist, state, finish = front(on_width=paths.append)
    path, = paths
    clock = sum(hist.values())
    assert a == clock-path.ticks and b <= clock <= rest[0][0]
    prefix = width_prefix(path, b-a)
    m = GapReplay(state, clock, rest)
    m.hist = hist
    grouped = Paired(state)
    grouped.hist = hist.copy()

    def compare():
        assert m.clock == sum(m.hist.values()) and m.hist == grouped.hist
        assert m.s == grouped.s

    sweep(m)
    sweep(grouped)
    compare()
    seq, setup, (seq2, outer, cleanup) = reconstruction()
    seq3, (loop, test, term), restore = outer
    assert seq == seq2 == seq3 == ".seq" and loop == ".loop"
    m.run(setup)
    grouped.run(setup)
    for _ in range(49 if full else 2):
        assert m.issue(test) and grouped.issue(test)
        m.run(term)
        grouped.run(term)
        compare()
    if full:
        assert not m.issue(test) and not grouped.issue(test)
        for part in (restore, cleanup):
            m.run(part)
            grouped.run(part)
            compare()
        for z in caller_tail(m.s, finish):
            m.emit(z)
    rows = ((a, prefix),) + m.finish()
    assert m.clock == trace.steps
    assert [(pos, pos+len(words)) for pos, words in rows] == gaps
    for pos, words in rows:
        for j, z in enumerate(words, pos):
            assert trace.word(j) == z, (j, z)
    return rows


def dense_check():
    """Compare all positions and split runs against the one-step interpreter."""
    if not __debug__:
        raise RuntimeError("enable assertions")
    wires = unit({k: k for k in "abcdefg"})
    tests = steps = 0
    for width in (1, 3, 6, 19):
        for op in ("addFlow", "subFlow"):
            for x in (0, -1, 5, -6):
                for y in (0, -1, 7, -8):
                    program = (".seq", primitive("zeroWord", "pw", "base", "z"), (op, wires))
                    ref = LiteralReconstruction([])
                    ref.stacks["pw"] = [True]*width
                    for k, value in (("a", x), ("b", y)):
                        ref.stacks[k] = [bool((value >> i) & 1) for i in reversed(range(width))]
                    state = {k: runs(bits) for k, bits in ref.contents().items()}
                    ref.run(program)
                    spans = [(i, min(i+3, ref.clock)) for i in range(1, ref.clock, 5)]
                    for gaps in ([(0, ref.clock)], spans):
                        m = GapReplay(state, 0, gaps)
                        m.run(program)
                        assert m.finish() == tuple((a, tuple(ref.codes[a:b])) for a, b in gaps)
                        assert m.hist == Counter(ref.codes)
                        assert {k: t for k, t in m.s.items() if t} == {
                            k: runs(bits) for k, bits in ref.contents().items()}
                        tests += 1
                        steps += sum(b-a for a, b in gaps)
    return tests, steps


@lru_cache(maxsize=2)
def residual(full):
    """Sweep again with actual issued lengths. Each long gap must survive intact."""
    rows = result(full)
    steps, old, _, gaps, *_ = previous(full)
    spans = list(intervals(full))
    long = [(a, b) for a, b in uncovered(steps, spans) if b-a > LIMIT]
    spans.extend((i, i+len(words)) for i, words in rows)
    left = list(uncovered(steps, spans))
    assert long == left and len(left)+len(rows) == gaps
    issued = sum(len(words) for _, words in rows)
    missing = sum(b-a for a, b in left)
    assert old+issued+missing == steps
    return (issued, old+issued, missing, len(left), left[0][0], left[-1][1]-1,
            min(b-a for a, b in left))


def predictions(full):
    for halt in ([False, True] if full else [False]):
        terms = 49 if halt else 2
        rows = result(halt)
        for start, words in rows:
            yield f"PairedGap {terms} {start} {','.join(map(str, words))}."
        issued, total, missing, gaps, first, last, least = residual(halt)
        yield (f"PairedResidual terms {terms} cap {LIMIT} filled {len(rows)} issued {issued} "
               f"distinct {total} missing {missing} gaps {gaps} first {first} last {last} "
               f"shortest {least}.")


if __name__ == "__main__":
    print("Small comparisons, issued", dense_check(), flush=True)
    for halt in (False, True):
        rows = result(halt)
        print("Full, gaps, residual", halt, len(rows), residual(halt), flush=True)
