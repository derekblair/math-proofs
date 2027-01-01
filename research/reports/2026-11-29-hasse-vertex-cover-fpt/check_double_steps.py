"""Check the three doublings of the empty-input width.

A slice belongs to one label and may include its final failed read.
C receives the parsed instruction and entry state, never the expected
answer. Check all ten returned heights, pc and length against the
independent width route. Credit only adjacent slices of the open gap.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from pathlib import Path
import subprocess

from check_cube_rows import M
from check_flow import unary_labels
from check_gap_replay import result
from check_issued_ranges import intervals, uncovered
from check_paired_index import paired_index
from check_steps import width_program
from check_width_ledger import prefix
from check_width_route import route
from check_width_stream import LONG_ROWS, extended_windows, schedule


@lru_cache(None)
def labels():
    code, _, _, _ = unary_labels(("observe", "width", width_program()), "width")
    return {id(tree): i for i, (tree, _, _) in enumerate(code.values())}


def slices(m, per_loop=10):
    assert 2 <= m <= M and 0 < per_loop <= m**3
    for level in range(3):
        length = (m**3 << level)+1
        count = per_loop << level
        for loop in range(5):
            for i in range(count):
                yield level, loop, length*i//count, length*(i+1)//count


def request(path, level, loop, first, end, fault=-1):
    m = path.source(0)[1][1]
    assert 0 <= level < 3 and 0 <= loop < 5
    length = (m**3 << level)+1
    assert 0 <= first < end <= length
    data, windows, _ = schedule(path, 1)
    start = windows[1][1] + 5*(m**3*((1 << level)-1)+level) + loop*length
    a, b = start+first, start+end
    assert windows[1][1] <= a < b <= windows[2][0]
    tree, state, branch = path.source(a)
    last, final, _ = path.source(b)
    pc, stop = labels()[id(tree)], labels()[id(last)]
    assert branch is (first+1 < length)
    assert pc == 19-5*level-loop and stop == pc-(end == length)
    lines = [(m, level, loop, first, end), (pc, *data["code"][pc]),
             (pc, *state), (fault,)]
    return "\n".join(" ".join(map(str, row)) for row in lines)+"\n", (a, b), (b-a, stop, *final)


def run(executable, path, level, loop, first, end):
    message, span, want = request(path, level, loop, first, end)
    out = subprocess.check_output([executable], text=True, input=message)
    got = tuple(map(int, out.split()))
    assert got == want, (level, loop, first, end, got, want)
    return span


def union(full, path, spans):
    """Rebuild the old union with the cube rows and subtract just these slices."""
    base = prefix()[0]
    _, windows, _ = schedule(path, LONG_ROWS)
    old = extended_windows(path, base, windows[0], LONG_ROWS)
    cube = old[0][1], old[1][0]
    steps = paired_index(full).steps
    prior = [*old, cube, *intervals(full), *((a, a+len(ws)) for a, ws in result(full))]
    before = list(uncovered(steps, prior))
    start, stop = before[0]
    assert (start, stop) == (old[1][1], old[2][0])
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


def receipts(path, logs, end):
    """Require an exact prefix of the ordered slice records, ignoring old totals."""
    cuts = list(slices(M))
    assert 0 < end <= len(cuts)
    records = (line for log in logs for line in log.read_text().splitlines()
               if not line.startswith("Terms "))
    spans = []
    for i, cut in enumerate(cuts[:end]):
        _, (a, b), _ = request(path, *cut)
        expected = ("Slice", i, *cut, "local", a, b, "issued", b-a)
        assert next(records, None) == " ".join(map(str, expected)), i
        assert not spans or spans[-1][1] == a
        spans.append((a, b))
    assert next(records, None) is None
    return spans


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("executable", type=Path, nargs="?")
    parser.add_argument("--logs", type=Path, nargs="+", help="audit earlier slice records")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--first", type=int, default=0)
    parser.add_argument("--end", type=int, default=350)
    args = parser.parse_args()
    path = route(M, 0)
    cuts = list(slices(M))
    assert 0 <= args.first < args.end <= len(cuts)
    if args.logs:
        assert not args.first and args.executable is None
        spans = receipts(path, args.logs, args.end)
    else:
        assert args.executable is not None
        spans = []
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            tasks = [pool.submit(run, args.executable.resolve(), path, *cut)
                     for cut in cuts[args.first:args.end]]
            for i, task in enumerate(tasks, args.first):
                a, b = task.result()
                assert not spans or spans[-1][1] == a
                spans.append((a, b))
                print("Slice", i, *cuts[i], "local", a, b, "issued", b-a, flush=True)
    if not args.first:
        for full in (False, True):
            print("Terms", 49 if full else 2, "added, distinct, missing, gaps, first gap",
                  union(full, path, spans), flush=True)
