"""Continue at the first uncovered position after width construction.

Python issues the mask reader and the first zero digit again. Only
then does C take over the three live tapes, one instruction at a time.
The alternating prediction is checked against the paired dispatch index.
"""
from bisect import bisect_right
from pathlib import Path
import subprocess
import sys

from check_paired_front import front
from check_paired_index import paired_index
from check_paired_samples import program
from check_step_witness import Witness
from check_width import primitive
from check_width_route import Uniform


def seq(tree):
    if tree[0] == ".seq":
        yield from seq(tree[1])
        yield from seq(tree[2])
    else:
        yield tree


def loop():
    reader, transfer, sample, *_ = seq(program())
    op, test, body = sample
    assert op == ".loop"
    move, zero, restore, *_ = seq(body)
    assert (".seq", zero, restore) == primitive("zeroWord", "pw", "base", "z")
    return reader, transfer, test, move, zero


def resume():
    hist, state, _ = front()
    width_exit = sum(hist.values())
    assert width_exit == 10774805354764982
    m = Witness([])
    ((one, width),) = state.pop("pw")
    assert one == 1 and width == 8*66283**3
    m.stacks["pw"] = Uniform(width)
    for key, tape in state.items():
        m.stacks[key] = [bool(b) for b, n in reversed(tape) for _ in range(n)]
    reader, transfer, test, move, zero = loop()
    m.run(reader)
    m.run(transfer)
    assert m.issue(test)
    m.run(move)
    assert m.issue(zero[1])
    m.run(zero[2])
    assert m.stacks["base"] == [True] and m.stacks["z"] == [False]
    assert m.stacks["pw"].count == width-1
    assert m.clock == len(m.codes) == 5494
    trace = paired_index(False)
    assert all(trace.word(width_exit+j) == z for j, z in enumerate(m.codes))
    begin = width_exit+m.clock
    # Read the complete alternating block, excluding its short prefix.
    i = bisect_right(trace._ends, begin)
    assert i > 0
    left = trace._ends[i-1]+trace._offsets[i]-trace._offsets[i-1]
    assert left == begin-2 and trace._ends[i] == left+2*width
    words = trace._first[i], trace._second[i]
    assert words == (39, 8)
    return begin, m.stacks["pw"].count, words


def message(live, steps, words):
    _, _, _, _, zero = loop()
    _, test, step = zero
    assert test[:2] == (".take", "pw") and test[2][None] == (".jump", False)
    assert test[2][True] == (".put", "base", True, (".jump", True))
    assert step == (".step", (".put", "z", False, (".jump", None)))
    keys = ("pw", "base", "z")
    yes, body = test[2][True], step[1]
    data = [(steps, 0, live, 1, 1),
            (keys.index(test[1]), keys.index(yes[1]), int(yes[2]), 1, words[0]),
            (-1, keys.index(body[1]), int(body[2]), 0, words[1])]
    return "\n".join(" ".join(map(str, row)) for row in data)+"\n"


def scalar(exe, live, steps, words):
    if not __debug__:
        raise RuntimeError("enable assertions")
    assert 0 <= steps <= 2*live
    raw = subprocess.check_output([exe], text=True, input=message(live, steps, words))
    state = tuple(map(int, raw.split()))
    assert state == (steps, steps%2, live-(steps+1)//2, 1+(steps+1)//2, 1+steps//2)
    return state


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    exe, = sys.argv[1:]
    begin, live, words = resume()
    print("First zero loop, begin, remaining marks, words", begin, live, words, flush=True)
    state = scalar(Path(exe).resolve(), live, 2**37, words)
    print("Scalar end, steps, PC, pw, base, z", begin+state[0], *state, flush=True)
