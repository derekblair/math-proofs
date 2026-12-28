"""Check disjoint slices of the first remaining width gap, in row order.

Pass a compiled check_cube_rows.c executable. Only the initial cut of
each slice and three instructions from the parsed program go to C.
Check every return, including adjacency, before crediting any coverage.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess

from check_gap_replay import result
from check_issued_ranges import intervals, uncovered
from check_paired_index import paired_index
from check_steps import boundaries
from check_width_ledger import prefix
from check_width_route import route
from check_width_stream import LONG_ROWS, extended_windows, schedule

M = 66283
STOP = M*M-M


def request(path, first, end, fault=-1):
    m = path.source(0)[1][1]
    assert 0 <= first < end <= m*m
    data, _, expected = schedule(path, 1)
    cube, test, _ = expected[0]
    code = data["code"]
    copy = code[test][3]
    restore = code[copy][4]
    stride = boundaries(0, m)[1]
    a, b = cube+first*stride, cube+end*stride
    tree, state, branch = path.source(a)
    assert branch is True and tree is path.source(cube)[0]
    tree, final, branch = path.source(b)
    assert tree is path.source(cube)[0] and branch is (end < m*m)
    lines = [(m, first, end), *((k, *code[k]) for k in (test, copy, restore)),
             (test, *state), (fault,)]
    return "\n".join(" ".join(map(str, row)) for row in lines)+"\n", (a, b), (b-a, test, *final)


def run(executable, path, first, end):
    message, span, want = request(path, first, end)
    out = subprocess.check_output([executable], text=True, input=message)
    got = tuple(map(int, out.split()))
    assert got == want, (first, end, got, want)
    return span


def union(full, path, spans):
    """Recompute the tranche 80 complement, then remove exactly the new range."""
    base = prefix()[0]
    _, windows, _ = schedule(path, LONG_ROWS)
    old = extended_windows(path, base, windows[0], LONG_ROWS)
    steps = paired_index(full).steps
    prior = [*old, *intervals(full), *((a, a+len(ws)) for a, ws in result(full))]
    before = list(uncovered(steps, prior))
    start, stop = before[0]
    assert (start, stop) == (old[0][1], old[1][0])
    pos = start
    for a, b in spans:
        assert base+a == pos < base+b <= stop
        pos = base+b
    assert start < pos
    after = list(uncovered(steps, [*prior, *((base+a, base+b) for a, b in spans)]))
    assert after == ([(pos, stop)] if pos < stop else []) + before[1:]
    missing = sum(b-a for a, b in after)
    assert missing + pos-start == sum(b-a for a, b in before)
    return pos-start, steps-missing, missing, len(after), after[0]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("executable", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--slices", type=int, default=128)
    parser.add_argument("--end", type=int, default=STOP)
    args = parser.parse_args()
    assert LONG_ROWS < args.end <= STOP and 0 < args.slices <= args.end-LONG_ROWS
    path = route(M, 0)
    cuts = [LONG_ROWS+(args.end-LONG_ROWS)*i//args.slices for i in range(args.slices+1)]
    spans = []
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        tasks = [pool.submit(run, args.executable.resolve(), path, a, b)
                 for a, b in zip(cuts, cuts[1:])]
        for first, end, task in zip(cuts, cuts[1:], tasks):
            a, b = task.result()
            assert not spans or spans[-1][1] == a
            spans.append((a, b))
            print("Rows", first, end, "local", a, b, "issued", b-a, flush=True)
    for full in (False, True):
        print("Terms", 49 if full else 2, "added, distinct, missing, gaps, first gap",
              union(full, path, spans), flush=True)
