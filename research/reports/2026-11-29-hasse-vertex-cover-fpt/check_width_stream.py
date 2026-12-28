"""Check individual width instructions beyond the two-pass prefix.

Send the parsed label table to a bounded-storage Node interpreter.
Keep the absolute positions in Python. Two windows start at calculated
states, after the middle cube rows and after the three doublings.
"""
import json
import argparse
from pathlib import Path
import subprocess

from check_flow import unary_labels
from check_gap_replay import result
from check_issued_ranges import intervals, uncovered
from check_paired_front import front
from check_paired_index import paired_index
from check_steps import boundaries, width_program
from check_width_ledger import extend, prefix
from check_width_route import KEYS

SCRIPT = Path(__file__).with_suffix(".js")
PREFIX_ROWS = 16*66283
LONG_ROWS = 32*66283


def decode(tree):
    """Take a true bit if available, then perform zero to two pushes."""
    op = tree[0]
    assert op in (".take", ".put")
    src = -1
    if op == ".take":
        src = KEYS.index(tree[1])
        assert tree[2][None] == (".jump", False)
        tree = tree[2][True]
    puts = []
    while tree[0] == ".put":
        _, dest, bit, tree = tree
        assert bit is True or (src != -1 and bit == "b")
        puts.append(KEYS.index(dest))
    assert len(puts) <= 2 and tree == (".jump", None if src == -1 else True)
    return [src] + puts + [-1]*(2-len(puts))


def schedule(path, rows):
    code, _, entry, exit_pc = unary_labels(("observe", "width", width_program()), "width")
    labels = {key: i for i, key in enumerate(code)}
    labels[exit_pc] = -1
    instructions = [decode(tree) + [labels[yes], labels[no]] for tree, yes, no in code.values()]

    def cut(j):
        if j == path.ticks:
            return [-1, list(path.end[0])]
        tree, state, _ = path.source(j)
        label, = (labels[k] for k, (t, _, _) in code.items() if t is tree)
        return [label, list(state)]

    m = path.source(0)[1][1]
    assert path.source(0)[1] == (0, m)+(0,)*8 and 0 < 2*rows <= m*m
    setup, stride = boundaries(0, m)
    cube = setup+m*stride+m+2
    stop = cube+rows*stride
    resume = cube+(m*m-rows)*stride
    double = cube+m*m*stride+m*m+2
    drain = path.ticks-(m*m+3*m+6)
    assert stop <= resume < double < drain
    data = dict(code=instructions, entry=labels[entry], m=m, rows=rows,
                resume=cut(resume), drain=cut(drain))
    windows = [(0, stop), (resume, double), (drain, path.ticks)]
    expected = [[b-a, *cut(b)] for a, b in [(0, cube), *windows]]
    return data, windows, expected


def issue(data):
    return json.loads(subprocess.check_output(
        ["node", str(SCRIPT)], input=json.dumps(data), text=True))


def run(path, rows):
    data, windows, expected = schedule(path, rows)
    assert issue(data) == expected
    return windows


def run_prefix(path, rows, cuts=()):
    """Issue one continuous window. Only row numbers go to the interpreter."""
    data, windows, expected = schedule(path, rows)
    del data["resume"], data["drain"]
    checkpoints = [schedule(path, j)[2][1] for j in cuts]
    assert issue(dict(data, prefixOnly=True, cuts=cuts)) == [expected[0], *checkpoints, expected[1]]
    return windows[0]


def coverage(full, windows):
    steps = paired_index(full).steps
    spans = [*intervals(full), *((i, i+len(ws)) for i, ws in result(full))]
    end = prefix()[-1]
    before = list(uncovered(steps, [(0, end), *spans]))
    _, total, missing, gaps = extend(full)
    assert before[0] == (end, windows[-1][1])
    (start, a), (b, c), (d, _) = windows
    assert start < end < a < b < c < d
    after = list(uncovered(steps, [*windows, *spans]))
    assert after == [(a, b), (c, d), *before[1:]]
    added = a-end+c-b+windows[-1][1]-d
    assert len(after) == gaps+1 and sum(y-x for x, y in after) == missing-added
    return added, total+added, missing-added, len(after)


def predictions(full):
    """The smaller online checks in the Lean driver, independent of Node."""
    from check_entry import entry_charges
    from check_empty_clock import prices
    m = 66283
    first, _, scale = entry_charges(0)
    setup, stride = boundaries(0, m)
    test = first+scale+setup+m*stride
    cube = test+m+2
    yield (f"PairedTandem width {test-stride} test {test} cube {cube} "
           f"stop {cube+2*stride} mismatch {cube-1}.")
    if full:
        halt = prices(0)[0]
        yield f"PairedTandem tail {halt-94} short {halt-1} halt {halt}."


def extended_windows(path, base, front_window, rows=PREFIX_ROWS):
    """Combine the live prefix with the two previously checked restarts."""
    _, old, _ = schedule(path, 66283)
    _, expected, _ = schedule(path, rows)
    assert front_window == expected[0] and old[0][1] < front_window[1] < old[1][0]
    return [(base+a, base+b) for a, b in [front_window, *old[1:]]]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--prefix", action="store_true", help="repeat the tranche 79 prefix")
    mode.add_argument("--long", action="store_true", help="check both earlier stops and continue")
    args = parser.parse_args()
    paths = []
    hist, _, _ = front(on_width=paths.append)
    path, = paths
    base = sum(hist.values())-path.ticks
    assert base == prefix()[0]
    if args.prefix or args.long:
        rows = LONG_ROWS if args.long else PREFIX_ROWS
        cuts = (66283, PREFIX_ROWS) if args.long else ()
        windows = extended_windows(path, base, run_prefix(path, rows, cuts), rows)
    else:
        windows = [(base+a, base+b) for a, b in run(path, 66283)]
    for a, b in windows[:1] if args.prefix or args.long else windows:
        print("Checked", a, b, b-a, flush=True)
    if args.prefix:
        print("Added since tranche 78", (PREFIX_ROWS-66283)*boundaries(0, 66283)[1], flush=True)
    if args.long:
        print("Added since tranche 79", (LONG_ROWS-PREFIX_ROWS)*boundaries(0, 66283)[1], flush=True)
    for full in (False, True):
        print("Terms", 49 if full else 2, "added since tranche 77, distinct, missing, gaps",
              coverage(full, windows), flush=True)
