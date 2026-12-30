"""Individual bit tests between a probe of each sample division
and the window at that scan's failed read. All offsets are zero based.
Run with assertions enabled and the AVX2 executable from check_div_gap.c.
For an interrupted log, keep the original rows and use --after-prefix
to write the missing suffix to a separate file. Concatenate the two
files in order before checking the complete native receipt.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from itertools import islice
from pathlib import Path
import subprocess

from check_affine import W, START, band, column
from check_affine_focus import seek
from check_paired_index import paired_index
from check_paired_scans import RADIUS
from check_scan_replay import row_start


def schedule(full=False):
    """Yield the gap, dispatch clock, input and row from the paired index."""
    trace = paired_index(full)
    for k, (a, c) in enumerate(islice(trace.column_passes(), 49)):
        assert c.div and (c.w, c.x, c.y) == (W, 1, 1)
        probe = W*W//3 + W//5 + 4*k*W*W
        i, offset = divmod(probe-a, c.stride)
        scan, col = divmod(offset-1, W+1)
        assert 0 < i < W-1 and scan == (0 if k%2 else 3)
        lo, hi = probe+1, probe+W-col-RADIUS
        assert lo < hi and trace.word(lo) == trace.word(hi-1) == 793
        assert trace.word(hi+RADIUS) == (5 if scan else 28)
        yield k, lo, hi, a, c, i, scan


def later(full=False):
    """The three subsequent probes per sample, keyed by global probe number."""
    trace = paired_index(full)
    for k, _, _, start, c, *_ in schedule(full):
        phases = set()
        for p in range(4*k, 4*k+4):
            pos = W*W//3 + W//5 + p*W*W
            i, offset = divmod(pos-start, c.stride)
            scan, col = divmod(offset-1, W+1)
            assert 0 < i < W-2 and 0 <= scan < 4 and 0 < col < W
            phases.add(scan)
            if p == 4*k:
                continue
            lo, hi = pos+1, pos+W-col-RADIUS
            assert lo < hi and trace.word(lo) == trace.word(hi-1) == 793
            assert trace.word(hi+RADIUS) == (5 if scan else 28)
            yield p, lo, hi, start, c, i, scan
        assert phases == set(range(4))


def state(tapes):
    for tape in tapes:
        yield sum(n for _, n, _ in tape)
        yield tape[0][1] if tape and tape[0][0] == 0 else 0


def request(c, i, scan, begin, end, tape=-1, fault=-1):
    """begin and end are offsets from the factor test of row i."""
    assert c.div and 1 <= begin < end <= c.stride
    pc, s, _ = band(True, START, row_start(c, i), 0, dense=True)
    pc, s, spare = seek(True, pc, s, begin-1)
    assert not spare and pc == {0: ("cmp", 0, 0, 0), 1: ("restore", 0, 0),
                                2: ("sub", 0, 0, 0), 3: ("restore",)}[scan]
    target, reads, writes = column(True, pc, s)
    assert target == pc and all(bit == 0 for _, bit in writes)
    n = end-begin
    assert all(s[j][0][0] == 0 and s[j][0][1] > n for j in reads)
    next_pc, final, spare = seek(True, pc, s, n)
    assert next_pc == pc and not spare
    # Beyond the leading zeros the entry tapes must be unchanged.
    for before, after in zip(s, final, strict=True):
        def suffix(t):
            return t[1:] if t and t[0][0] == 0 else t
        assert suffix(before) == suffix(after)
    word = c.word(i*c.stride+begin)
    assert word == c.word(i*c.stride+end-1) == 793
    data = (n, scan, *reads, *(j for j, _ in writes), word, *state(s), tape, fault)
    return " ".join(map(str, data))+"\n", (n, scan, word, *state(final))


def slices(plan, parts):
    assert parts > 0
    for k, lo, hi, a, c, i, scan in plan:
        base = a + i*c.stride
        for j in range(parts):
            left = lo + (hi-lo)*j//parts
            right = lo + (hi-lo)*(j+1)//parts
            data, want = request(c, i, scan, left-base, right-base)
            yield (k, j, left, right), data, want


def record(key, result):
    return "Division " + " ".join(map(str, (*key, *result)))


def after_prefix(items, path):
    """Check saved cuts and predicted returns, then issue only new work.

    Matching bytes do not prove that earlier native calls ran. Retain
    the original execution evidence separately. Never print saved rows.
    """
    done = 0
    with path.open("rb") as saved:
        for line in saved:
            if done == len(items):
                raise ValueError("saved prefix exceeds requested intervals")
            key, _, want = items[done]
            if line != (record(key, want)+"\n").encode("ascii"):
                raise ValueError(f"invalid or incomplete saved row {done}")
            done += 1
    if not done:
        raise ValueError("empty saved prefix")
    return items[done:]


def run(exe, item):
    key, data, want = item
    out = subprocess.check_output([exe], input=data, text=True)
    got = tuple(map(int, out.split()))
    assert got == want, (key, got, want)
    return record(key, got)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = ArgumentParser()
    parser.add_argument("exe", type=Path)
    parser.add_argument("--first", type=int, default=0)
    parser.add_argument("--end", type=int, required=True)
    parser.add_argument("--parts", type=int,
                        help="slices per gap (default 32, or 56 with --later)")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--later", action="store_true",
                        help="index the 147 later probes in sample order, skipping first probes")
    parser.add_argument("--after-prefix", type=Path,
                        help="check a saved log prefix and emit only the remaining rows")
    args = parser.parse_args()
    if args.parts is None:
        args.parts = 56 if args.later else 32
    plan = list(later() if args.later else schedule())
    assert len(plan) == (147 if args.later else 49)
    assert 0 <= args.first < args.end <= len(plan)
    items = list(slices(plan[args.first:args.end], args.parts))
    if args.after_prefix is not None:
        items = after_prefix(items, args.after_prefix)
    with ThreadPoolExecutor(args.jobs) as pool:
        for line in pool.map(lambda item: run(args.exe.resolve(), item), items):
            print(line, flush=True)
