"""Carry the first copyWord through the fork and both restores.

Start after the published point move. Keep its action word separate from
the first word of this run. Native slices consume zero runs only. Issue
the three single ones and three empty tests on the live tapes. A saved
prefix is checked before issuing any new reads. Only the suffix is output.
"""
from argparse import ArgumentParser
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import subprocess

import check_point_move as move
from check_zero_finish import MAX_SLICE, W, primitive, program, seq

START = move.START+2*W+3
END = START+3*(W+1)
KEYS = ("one", "aux", "tmp", "b")


@lru_cache(None)
def instructions():
    _, _, sample, *_ = seq(program())
    loop = list(seq(sample[2]))[7]
    first, second, fork, restore, write, *_ = seq(loop[2])
    assert [first[1], second[1]] == list(move.instructions()[-1])
    steps = [fork, restore, write]
    assert steps == list(seq(primitive("copyWord", "one", "b", "tmp", "aux")))
    for step, (src, *targets) in zip(steps, ((0, 1, 2), (1, 0), (2, 3)), strict=True):
        branch = (".jump", True)
        for dst in reversed(targets):
            branch = (".put", KEYS[dst], "b", branch)
        assert step == (".loop", (".take", KEYS[src],
                        {False: branch, True: branch, None: (".jump", False)}), (".nop",))
    return tuple(step[1] for step in steps)


def shape(w, pos):
    """Four complete stacks in top-first order after pos instructions."""
    assert w > 0 and 0 <= pos <= 3*(w+1)
    def zeros(n):
        return [(0, n)] if n else []
    def rev(n):
        return zeros(n-1)+[(1, 1)] if n else []
    def low(n):
        return [(1, 1)]+zeros(n-1)
    leg, j = divmod(pos, w+1)
    if leg == 0:
        return (zeros(w-j) if j else low(w), rev(j), rev(j), [])
    target = low(w) if j == w else zeros(j)
    if leg == 1:
        return target, rev(w-j), rev(w), []
    if leg == 2:
        return low(w), [], rev(w-j), target
    return low(w), [], [], low(w)


def check(m, w, pos):
    assert tuple(m.s[k] for k in KEYS) == shape(w, pos)


def enter():
    m = move.entry_tapes()
    # The earlier move is grouped here. Its own receipt is checked in the union.
    for test in move.instructions()[-1]:
        m.loop(test, (".nop",))
    assert sum(m.hist.values()) == START-move.START
    assert not m.s["z"] and m.s["a"] == [(0, W)]
    check(m, W, 0)
    return m


def segment(w, pos):
    """Return the next action word and number of equal actions left."""
    assert 0 <= pos < 3*(w+1)
    leg, j = divmod(pos, w+1)
    if j == w:
        return 5, 1
    if leg == 0:
        return (168, w-j) if j else (199, 1)
    return (33, w-1-j) if j < w-1 else (39, 1)


def record(a, b, word, heights):
    return "PointCopy "+" ".join(map(str, (START+a, START+b, word, *heights)))+"\n"


def receipts(rows, w):
    pos = pages = vectors = bits = literal = 0
    for row in rows:
        hi = int(row.split()[2])-START
        word, left = segment(w, pos)
        n = hi-pos
        assert 0 < n <= min(left, MAX_SLICE)
        heights = [sum(count for _, count in t) for t in shape(w, hi)]
        assert row == record(pos, hi, word, heights).encode("ascii")
        if word in (33, 168):
            pages += n//8192
            vectors += n%8192//256
            bits += n%256
        else:
            literal += 1
        pos = hi
    assert pos > 0 and pos == 8192*pages+256*vectors+bits+literal
    return pos, (pages, vectors, bits, literal)


def completed_copy():
    """Recover the published run for accounting only, without native reads."""
    rows = []
    pos = 0
    while pos < END-START:
        word, left = segment(W, pos)
        stop = pos+min(left, 2**42)
        heights = [sum(n for _, n in stack) for stack in shape(W, stop)]
        rows.append(record(pos, stop, word, heights).encode("ascii"))
        pos = stop
    assert sha256(b"".join(rows)).hexdigest() == "06464cd1c9c2ffd87960326589f0f08c729e3e9d6b751e711db9bdc1457a5d74"
    return rows


def native(exe, m, w, leg, word, n):
    test = instructions()[leg]
    src, put = test[1], test[2][False]
    dst = put[1]
    assert m.s[src][0][0] == 0 and m.s[src][0][1] >= n
    if leg == 0:
        other = put[3][1]
        data = (w, n, m.size(src), m.size(dst), m.size(other),
                KEYS.index(src), KEYS.index(dst), KEYS.index(other), 0, 1, word, -1)
        mode = "--fork-zeros"
    else:
        # Leave the buried one on the source for the next literal instruction.
        data = (w-1, m.size(dst), n, m.size(dst), m.size(src)-1, 1, 0, 0, 1, word, -1)
        mode = "--zeros"
    result = subprocess.check_output([exe, mode], input=" ".join(map(str, data))+"\n", text=True)
    done, action, *heights = map(int, result.split())
    assert (done, action) == (n, word)
    if leg == 0:
        one, aux, tmp = heights
        assert one == m.size(src)-done and aux == m.size(dst)+done and tmp == m.size(other)+done
        m.push(other, False, tmp-m.size(other))
        remaining = one
    else:
        target, zeros = heights
        assert target == m.size(dst)+done and zeros == m.size(src)-1-done
        remaining = zeros+1
    assert m.pop(src, m.size(src)-remaining) is False
    m.push(dst, False, done)


def advance(exe, m, w, stop, size, prefix=None):
    if not __debug__:
        raise RuntimeError("enable assertions")
    assert 0 < size <= MAX_SLICE and 0 < stop <= 3*(w+1)
    check(m, w, 0)
    pos = 0
    if prefix is not None:
        pos, _ = receipts(prefix, w)
        assert pos <= stop
        for k, t in zip(KEYS, shape(w, pos), strict=True):
            m.s[k] = t
    while pos < stop:
        leg = pos//(w+1)
        word, left = segment(w, pos)
        n = min(left, size, stop-pos)
        if word in (168, 33):
            native(exe, m, w, leg, word, n)
        else:
            count = m.hist[word]
            assert m.issue(instructions()[leg]) is (word != 5)
            assert m.hist[word] == count+1 and n == 1
        check(m, w, pos+n)
        yield record(pos, pos+n, word, [m.size(k) for k in KEYS])
        pos += n


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("exe", type=Path)
    parser.add_argument("--slice-size", type=int, default=2**41)
    parser.add_argument("--stop", type=int, default=END, help="exclusive absolute clock")
    parser.add_argument("--after-prefix", type=Path)
    args = parser.parse_args()
    rows = args.after_prefix.read_bytes().splitlines(keepends=True) if args.after_prefix else None
    for line in advance(args.exe.resolve(), enter(), W, args.stop-START, args.slice_size, rows):
        print(line, end="", flush=True)
