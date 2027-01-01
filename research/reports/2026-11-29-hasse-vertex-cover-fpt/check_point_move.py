"""Advance the *first* remaining gap after both zero words.

Start with the sample test on point, then move the zero word z via tmp
to the left operand a. Run serially, feeding returned heights directly
into the next transfer. Each uniform page reuse reads fresh source bits.
--after-prefix validates an earlier log and emits only the new suffix.
"""
from argparse import ArgumentParser
from functools import lru_cache
from hashlib import sha256
from itertools import chain
from pathlib import Path
import subprocess

from check_paired_front import front
from check_paired_tape import Tapes
from check_zero_finish import MAX_SLICE, RIGHT, W, primitive, program, seq

START = RIGHT+1
KEYS = ("z", "tmp", "a")


@lru_cache(None)
def instructions():
    reader, transfer, sample, *_ = seq(program())
    head = list(seq(sample[2]))
    point, loop = head[6:8]
    assert point == primitive("put", "one", True)
    assert loop[0] == ".loop"
    first, second, *_ = seq(loop[2])
    assert (".seq", first, second) == primitive("moveWord", "z", "a", "tmp")
    for i, step in enumerate((first, second)):
        assert step == primitive("moveAll", KEYS[i], KEYS[i+1])
        assert step[1][2][False] == (".put", KEYS[i+1], "b", (".jump", True))
    return reader, transfer, sample[1], head[:7], loop[1], (first[1], second[1])


def entry_tapes():
    """Recover the pre-test tapes by executing grouped instructions up to the cut."""
    reader, transfer, test, head, point, _ = instructions()
    hist, state, _ = front()
    m = Tapes(state)
    m.hist = hist.copy()
    m.run(reader)
    m.run(transfer)
    assert m.issue(test)
    for step in head[:-1]:
        m.run(step)
    assert sum(m.hist.values()) == RIGHT and m.s["one"] == [(0, W-1)]
    m.run(head[-1])
    assert m.s["one"] == [(1, 1), (0, W-1)] and m.s["point"] == [(1, 49)]
    assert not m.s["save"] and sum(m.hist.values()) == START
    m.hist.clear()
    assert m.issue(point)
    assert m.hist == {39: 1} and m.s["point"] == [(1, 48)] and m.s["save"] == [(1, 1)]
    assert m.s["z"] == [(0, W)] and not m.s["tmp"] and not m.s["a"]
    return m


def enter():
    m = entry_tapes()
    return tuple(m.size(k) for k in KEYS)


def heights(width, pos):
    assert 0 <= pos <= 2*width+3
    # pos counts positions from START, including the point test and
    # the empty test ending each transfer.
    j = min(width, max(0, pos-1))
    k = min(width, max(0, pos-width-2))
    return width-j, j-k, k


def record(lo, hi, word, state):
    return "PointMove " + " ".join(map(str, (START+lo, START+hi, word, *state))) + "\n"


def word_at(width, pos):
    assert 0 <= pos < 2*width+3
    return 39 if pos == 0 else 5 if pos in (width+1, 2*width+2) else 33


def receipts(lines, width):
    pos = pages = vectors = bits = 0
    for raw in lines:
        hi = int(raw.split()[2])-START
        word = word_at(width, pos)
        n = hi-pos
        if word == 33:
            assert 0 < n <= MAX_SLICE and hi <= (width+1 if pos <= width else 2*width+2)
            pages += n//8192
            vectors += n%8192//256
            bits += n%256
        else:
            assert n == 1
        assert raw == record(pos, hi, word, heights(width, hi)).encode("ascii")
        pos = hi
    assert pos > 0 and 8192*pages+256*vectors+bits == pos-1-(pos > width+1)-(pos > 2*width+2)
    return pos, (pages, vectors, bits)


def with_checkpoint(lines):
    """Assume the published run by digest. Do not emit predictions as observations."""
    rows = [record(0, 1, 39, (W,0,0))]
    for j in range(64):
        a = 1+j*2**41
        b = a+2**41
        rows.append(record(a, b, 33, heights(W, b)))
    prefix = "".join(rows).encode("ascii")
    assert sha256(prefix).hexdigest() == "b6666e18aea33102a08933aed1113f67ee02e6e3b977d3a16aacac56852a53f6"
    return chain(prefix.splitlines(keepends=True), lines)


def completed_move():
    """Reconstruct both legs for accounting after their original logs are gone."""
    rows = list(with_checkpoint([]))
    pos = 1+2**47
    for limit in (W+1, 2*W+2):
        while pos < limit:
            stop = min(pos+2**41, limit)
            rows.append(record(pos, stop, 33, heights(W, stop)).encode("ascii"))
            pos = stop
        rows.append(record(pos, pos+1, 5, heights(W, pos+1)).encode("ascii"))
        pos += 1
    assert sha256(b"".join(rows)).hexdigest() == "13cb8cf29ebfbafde39e99e4fdaa7ca9b43116a62df76ae3110182121f1c21d9"
    return rows


def request(width, i, state, n, fault=-1):
    assert 0 <= i <= 1 and 0 < n <= min(MAX_SLICE, state[i])
    test = instructions()[-1][i]
    src, dst = test[1], test[2][False][1]
    keys = (KEYS[i+1], KEYS[i])
    return (f"{width} {state[i+1]} {n}\n{state[i+1]} {state[i]}\n"
            f"{keys.index(src)} {keys.index(dst)} 0 1 33\n{fault}\n")


def advance(exe, width, pos, state, stop, size):
    assert 1 <= pos <= stop <= 2*width+3 and 0 < size <= MAX_SLICE
    assert state == heights(width, pos)
    while pos < stop:
        i = int(pos > width+1)
        if state[i]:
            n = min(state[i], stop-pos, size)
            out = subprocess.check_output([exe, "--zeros"], text=True, input=request(width, i, state, n))
            done, word, dst, src = map(int, out.split())
            assert (done, word) == (n, 33)
            state = (*state[:i], src, dst, *state[i+2:])
        else:
            m = Tapes()
            assert m.issue(instructions()[-1][i]) is False and m.hist == {5: 1}
            done, word = 1, 5
        assert state == heights(width, pos+done)
        yield record(pos, pos+done, word, state)
        pos += done


def execute(exe, stop, size, prefix, *, checkpoint=False):
    assert START < stop <= START+2*W+3
    state = enter()
    if prefix is None and not checkpoint:
        pos = 1
        print(record(0, pos, 39, state), end="", flush=True)
    else:
        rows = prefix.read_bytes().splitlines(keepends=True) if prefix else []
        if checkpoint:
            rows = list(with_checkpoint(rows))
        pos, _ = receipts(rows, W)
        # Use the last validated return even across a process restart.
        state = tuple(map(int, rows[-1].split()[4:]))
    for row in advance(exe, W, pos, state, stop-START, size):
        print(row, end="", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("exe", type=Path)
    parser.add_argument("--stop", type=int, required=True, help="exclusive absolute clock")
    parser.add_argument("--slice-size", type=int, default=2**41)
    parser.add_argument("--after-prefix", type=Path)
    parser.add_argument("--point-checkpoint", action="store_true",
                        help="start after the published run, interpreting --after-prefix as a suffix")
    args = parser.parse_args()
    execute(args.exe.resolve(), args.stop, args.slice_size, args.after_prefix, checkpoint=args.point_checkpoint)
