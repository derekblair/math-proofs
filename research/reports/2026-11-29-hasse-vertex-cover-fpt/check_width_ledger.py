"""Run the width setup and 128 complete square rows on the empty input.

Keep one instruction per byte in this unary part of the machine. Check
the whole word sequence against the two loop templates and all ten
register heights against the independently indexed path at the cuts.
"""
from functools import lru_cache

from check_flow import Cutoff
from check_gap_replay import result, residual
from check_issued_ranges import intervals, uncovered
from check_paired_front import front
from check_paired_index import paired_index
from check_step_witness import Witness
from check_steps import boundaries, width_program
from check_width_route import KEYS, Uniform

ROWS = 128


@lru_cache(maxsize=1)
def prefix():
    if not __debug__:
        raise RuntimeError("enable assertions")
    paths = []
    hist, _, _ = front(on_width=paths.append)
    path, = paths
    start = sum(hist.values())-path.ticks
    source = path.source(0)[1]
    n, scale, *scratch = source
    assert n == 0 and scale == 66283 and not any(scratch)
    setup, stride = boundaries(n, scale)

    class Square(Witness):
        def tick(self):
            if self.clock >= setup and (self.clock-setup) % stride == 0:
                j = (self.clock-setup)//stride
                state = tuple(self.stacks[k].count for k in KEYS)
                assert state == path.source(self.clock)[1]
                assert state == (0, scale, 1, scale-j, scale, scale*j, 0, j, 0, 0)
            super().tick()

    m = Square([])
    m.codes = bytearray()
    m.stacks = dict(zip(KEYS, map(Uniform, source), strict=True))
    m.fuel = setup+ROWS*stride
    try:
        m.run(width_program())
    except Cutoff:
        assert m.clock == m.fuel == len(m.codes)
    else:
        raise AssertionError("width builder returned inside the square")
    move = bytes([39])*scale + bytes([5])
    copy = bytes([199])*scale + bytes([5]) + move
    first = bytes([5, 5, 9]) + bytes([39, 199, 5, 39, 5])*scale + bytes([5]) + move + copy
    row = bytes([39]) + copy
    assert len(first) == setup and len(row) == stride
    assert m.codes[:setup] == first
    for j in range(ROWS):
        assert m.codes[setup+j*stride:setup+(j+1)*stride] == row
    return start, setup, stride, start+m.clock


@lru_cache(maxsize=2)
def extend(full):
    _, _, _, end = prefix()
    steps = paired_index(full).steps
    spans = list(intervals(full))
    spans.extend((i, i+len(ws)) for i, ws in result(full))
    before = list(uncovered(steps, spans))
    _, total, missing, gaps, first, *_ = residual(full)
    assert before[0][0] == first < end < before[0][1]
    after = list(uncovered(steps, [(0, end), *spans]))
    assert after == [(end, before[0][1]), *before[1:]]
    assert len(after) == gaps and sum(b-a for a, b in after) == missing-(end-first)
    return end-first, total+end-first, steps-(total+end-first), gaps


def predictions(full):
    start, setup, stride, end = prefix()
    yield f"PairedSquare start {start} setup {setup} rows {ROWS} stride {stride} stop {end}."
    for halt in ([False, True] if full else [False]):
        added, total, missing, gaps = extend(halt)
        yield (f"PairedPrefix terms {49 if halt else 2} through {end} added {added} "
               f"distinct {total} missing {missing} gaps {gaps}.")


if __name__ == "__main__":
    for line in predictions(True):
        print(line, flush=True)
