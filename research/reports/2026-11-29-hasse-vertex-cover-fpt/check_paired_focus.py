"""Issue the first 19 instructions of setup and each reconstruction visit.

Run the empty input from the header. Keep the live compressed stacks
between windows and stop recording at the first halt.
"""
from collections import Counter
from itertools import islice

import check_flow as flow
from check_affine import checkpoints
from check_empty_clock import prices
from check_lagrange import cost, positive
from check_paired_front import front, runs
from check_paired_full import LiteralReconstruction, Paired, reconstruction
from check_paired_samples import program, sweep
from check_step_witness import Witness, controllers


class Focus(Paired):
    words = None

    def begin(self):
        assert self.words is None
        self.words = []
        return sum(self.hist.values()), self.words

    def issue(self, tree, n=1):
        # A record scan can offer an entire repeated instruction. Split
        # off each observed instruction before processing the rest.
        if self.words is None:
            return super().issue(tree, n)
        assert n > 0
        copies = min(n, 19-len(self.words))
        for i in range(copies):
            before = self.hist.copy()
            nxt = super().issue(tree)
            if i == 0:
                label = nxt
            else:
                assert nxt == label
            ((word, count),) = (self.hist-before).items()
            assert count == 1
            self.words.append(word)
        if len(self.words) == 19:
            self.words = None
        if copies < n:
            rest = super().issue(tree, n-copies)
            assert rest == label
        return label

    def loop(self, test, body):
        # A two-instruction loop alternates test, body, test, body.
        while self.words is not None:
            if not self.issue(test):
                return
            self.run(body)
        super().loop(test, body)

    def arithmetic(self, op, u):
        assert self.words is None, "window entered a grouped arithmetic operation"
        super().arithmetic(op, u)


def visits(m):
    seq, setup, (seq2, outer, cleanup) = reconstruction()
    assert seq == seq2 == ".seq"
    start = m.begin()
    m.run(setup)
    yield start
    seq, (loop, test, term), restore = outer
    assert seq == ".seq" and loop == ".loop"
    while True:
        start = m.begin()
        if not m.issue(test):
            break
        m.run(term)
        yield start
    m.run(restore)
    m.run(cleanup)
    assert m.words is None
    yield start


def offsets(start, k, width):
    """Check observed positions against the separate loop prices."""
    yield start
    tick = start + cost("lagSetupCost", k, width)
    yield tick
    for i in range(k):
        tick += 1 + cost("readRecordCost", i, width) + cost("oneWeightCost", width)
        for j in range(k):
            tick += 2*j+5 + 3*min(i+1, j+1)+3 + 2
            tick += j+1 if i == j else cost("readPointCost", j, width) + cost("mulWeightCost", width)
        tick += k+2 + cost("addTermCost", width)
        yield tick


def caller_tail(state, finish):
    # The saved continuation checks all returned stacks before unpacking.
    # Replay the same return with a witness retaining the order as well.
    hist = finish(state)
    tail, = flow.continuations(controllers()[0], "pairedInterpolation")
    m = Witness([])
    for k, tape in state.items():
        m.stacks[k] = [bool(b) for b, n in reversed(tape) for _ in range(n)]
    halted = m.framed(tail, start=".body")
    assert halted and m.contents() == {".output": [True]}
    assert Counter(m.codes) == hist
    return m.codes


def observe(full):
    hist, state, finish = front()
    m = Focus(state)
    m.hist = hist
    sweep(m)
    k, w = m.size("cnt"), m.size("pw")
    assert k == 49
    start = next(checkpoints())[1]
    rows = zip(visits(m), offsets(start, k, w), strict=True)
    for (tick, words), expected in rows if full else islice(rows, 3):
        assert tick == expected and len(words) == 19
        yield tick, words
    if full:
        assert sum(hist.values()) == start + positive(k, w, 2)
        tail = caller_tail(m.s, finish)
        halt = sum(hist.values()) + len(tail)
        assert halt == prices(0)[0] and len(tail) >= 13
        pos = len(tail)-13
        yield halt-13, tail[pos:pos+19]


def predictions(full):
    for tick, words in observe(full):
        yield f"PairedFocus n 0 at {tick} words {','.join(map(str, words))}."


def dense_check():
    windows = steps = 0
    for w, mask in [(4, "1"), (16, "1111"), (24, "110111"), (49, "11111111")]:
        literal = LiteralReconstruction([])
        literal.stacks.update(mask=[b == "1" for b in mask], grid=[True]*len(mask), pw=[True]*w)
        literal.stacks[".work.wd"] = [True]*2
        m = Focus({k: runs(bits) for k, bits in literal.contents().items()})
        literal.run(program())
        sweep(m)
        expected = offsets(literal.clock, mask.count("1"), w)
        literal.run(reconstruction())
        for (tick, words), pos in zip(visits(m), expected, strict=True):
            assert tick == pos and words == literal.codes[pos:pos+19]
            windows += 1
        assert m.hist == Counter(literal.codes)
        assert {k: t for k, t in m.s.items() if t} == {
            k: runs(bits) for k, bits in literal.contents().items()}
        steps += literal.clock
    return windows, steps


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print("small windows and baseline instructions", dense_check())
    for line in predictions(True):
        print(line, flush=True)
