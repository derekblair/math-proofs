"""Random access to the empty paired run, from the delimiter to the first halt.

Store the chronological instructions, interleaving a loop test with its
body even when the tape interpreter batches their disjoint effects. The
width builder and arithmetic columns have their own local indices.
"""
from array import array
from bisect import bisect_right
from functools import lru_cache

from check_affine import checkpoints
from check_column_index import Columns
from check_empty_clock import prices
from check_paired_focus import caller_tail
from check_paired_front import front, runs
from check_paired_full import LiteralReconstruction, Paired, reconstruction
from check_paired_samples import program, sweep
from check_step_witness import Witness
from check_width_route import KEYS, Uniform


class Width:
    def __init__(self, path):
        self.path = path
        self.steps = path.ticks

    def word(self, j):
        code, src, branch, dst = self.path.edge(j)
        m = Witness([])
        m.stacks = dict(zip(KEYS, map(Uniform, src), strict=True))
        assert m.issue(code) is branch
        assert tuple(m.stacks[k].count for k in KEYS) == dst
        return m.codes[0]


class Index:
    """Each block has a short literal prefix and a long compressed suffix.

    Only the exclusive ends of the long sections use absolute clocks.
    Short instructions and the two words of a periodic section fit in
    unsigned shorts. A zero tag refers to the separate local indices.
    """

    def __init__(self):
        self.steps = 0
        self.columns = []
        self.column_keys = {}
        self._ends = []
        self._offsets = array('I')
        self._first = array('H')
        self._second = array('H')
        self._short = array('H')
        self._local = {}

    def _block(self, length, a, b):
        assert length > 0
        self.steps += length
        self._ends.append(self.steps)
        self._offsets.append(len(self._short))
        self._first.append(a)
        self._second.append(b)

    def local(self, part):
        if isinstance(part, Columns):
            self.columns.append((self.steps, part.div, part.w))
        self._local[len(self._ends)] = part
        self._block(part.steps, 0, 0)

    def column_passes(self):
        """Yield the first dispatch position and live input of each pass."""
        for i, part in self._local.items():
            if isinstance(part, Columns):
                yield self._ends[i]-part.steps, part

    def repeat(self, n, a, b=0):
        assert n > 0 and a > 0
        if n == 1 and not b:
            self._short.append(a)
            self.steps += 1
        elif n <= 16:
            words = (a, b) if b else (a,)
            self._short.extend(words*n)
            self.steps += n*len(words)
        else:
            self._block(2*n if b else n, a, b)

    def word(self, j):
        """Zero-based action word, or None outside this run."""
        if not 0 <= j < self.steps:
            return None
        i = bisect_right(self._ends, j)
        # Translate into the short array relative to the previous end.
        k = j-self._ends[i-1]+self._offsets[i-1] if i else j
        if i == len(self._ends) or k < self._offsets[i]:
            return self._short[k]
        pos = k-self._offsets[i]
        a, b = self._first[i], self._second[i]
        if a:
            return b if b and pos % 2 else a
        return self._local[i].word(pos)


class Indexed(Paired):
    def __init__(self, state, trace):
        super().__init__(state)
        self.trace = trace
        self.pending = None

    def can_pair(self, test, step):
        # Tapes.loop next issues the test and its one-instruction body.
        assert self.pending is None
        self.pending = ()
        return True

    def emit(self, z, n=1):
        if self.pending is None:
            self.trace.repeat(n, z)
        elif not self.pending:
            self.pending = (z, n)
        else:
            test, count = self.pending
            assert count == n
            self.trace.repeat(n, test, z)
            self.pending = None
        super().emit(z, n)

    def arithmetic(self, op, u):
        if op in ("mulFlow", "divFlow"):
            self.keys = tuple(u[k] for k in ("rhs", "out", "saved", "result"))
        super().arithmetic(op, u)

    def columns(self, div, w, x, y):
        assert self.pending is None
        self.trace.column_keys[self.trace.steps] = self.keys
        self.trace.local(Columns(div, w, x, y))
        return super().columns(div, w, x, y)

    def check(self):
        assert self.pending is None
        assert self.trace.steps == sum(self.hist.values())


@lru_cache(maxsize=2)
def paired_index(full: bool):
    if not __debug__:
        raise RuntimeError("enable assertions")
    trace = Index()

    def observe(pos, z, copies):
        if pos == trace.steps:
            assert copies == 1
            trace.repeat(1, z)
        else:
            # on_width already installed the path. Check each family.
            assert pos < trace.steps and trace.word(pos) == z

    hist, state, finish = front(observe, on_width=lambda path: trace.local(Width(path)))
    m = Indexed(state, trace)
    m.hist = hist
    m.check()
    sweep(m)
    m.check()
    records, two = checkpoints()
    assert trace.steps == records[1]
    if full:
        m.run(reconstruction())
        for z in caller_tail(m.s, finish):
            m.emit(z)
        assert trace.steps == prices(0)[0]
    else:
        seq, setup, (seq2, outer, _) = reconstruction()
        seq3, (loop, test, term), _ = outer
        assert seq == seq2 == seq3 == ".seq" and loop == ".loop"
        m.run(setup)
        for _ in range(2):
            assert m.issue(test)
            m.run(term)
        assert trace.steps == two[1]
    m.check()
    return trace


def dense_check():
    """Compare every indexed position with independent literal executions."""
    steps = 0
    for w, mask in [(4, "1"), (16, "1111"), (24, "110111"), (49, "11111111")]:
        literal = LiteralReconstruction([])
        literal.stacks.update(mask=[b == "1" for b in mask], grid=[True]*len(mask), pw=[True]*w)
        literal.stacks[".work.wd"] = [True]*2
        trace = Index()
        m = Indexed({k: runs(bits) for k, bits in literal.contents().items()}, trace)
        literal.run(program())
        sweep(m)
        literal.run(reconstruction())
        m.run(reconstruction())
        m.check()
        assert trace.steps == literal.clock
        assert trace.word(-1) is trace.word(trace.steps) is None
        for j, z in enumerate(literal.codes):
            assert trace.word(j) == z, (w, mask, j, z, trace.word(j))
        assert {k: t for k, t in m.s.items() if t} == {
            k: runs(bits) for k, bits in literal.contents().items()}
        steps += trace.steps
    return steps


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print("Literal positions compared", dense_check())
    for full in (False, True):
        trace = paired_index(full)
        print("Halt" if full else "Two terms", trace.steps, "column passes", len(trace.columns))
