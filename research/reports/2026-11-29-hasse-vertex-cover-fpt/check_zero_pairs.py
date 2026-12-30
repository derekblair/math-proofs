"""Extend the first uncovered zeroWord run after the scalar continuation.

Use run EXE --pairs N to check N transfer/push pairs. After interruption
pass --after-prefix LOG with the same or a larger total. Only new rows
are printed. Retain the original evidence and concatenate the two logs.
Use audit STREAM LOG --checkpoint JOB --pairs N on those complete rows.
STREAM is the unchanged ordered complement at the chosen probe restart.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import subprocess

from check_affine import W
from check_outside_order import indexed_match
from check_paired_index import paired_index
from check_probe_resume import BASES
from check_zero_prefix import message, resume

START = 10774942793723948
RIGHT = 24752891320555455
PAST = 1 + 2**36
LEFT = W - PAST
MAX_SLICE = 2**42
WORDS = (39, 8)


def entry():
    clock, live, words = resume()
    assert clock+2**37 == START and live-2**36 == LEFT and words == WORDS
    assert START+2*LEFT == 15434167343365466 < RIGHT


def state(width, done):
    return 0, width-done, done, done


def request(width, first, count, tape=-1, fault=-1):
    """Send the two instructions parsed from zeroWord and the entry heights."""
    assert 0 <= first < first+count <= width and count <= MAX_SLICE
    _, transfer, push = message(width-first, 2*count, WORDS).splitlines()
    pc, pw, base, z = state(width, first)
    return (f"{width} {first} {count}\n{pc} {pw} {base} {z}\n"
            f"{transfer}\n{push}\n{tape} {fault}\n")


def run(exe, width, first, count):
    raw = subprocess.check_output([exe], input=request(width, first, count), text=True)
    result = tuple(map(int, raw.split()))
    assert result == (2*count, *WORDS, *state(width, first+count))
    return result


def record(offset, result):
    start = START+2*offset
    return "ZeroPairs " + " ".join(map(str, (start, start+result[0], *result))) + "\n"


def receipts(lines, pairs, *, partial=False):
    """Use the returned length to recover each cut, including short last slices."""
    assert 0 < pairs <= LEFT
    done = pages = vectors = tail = 0
    for line in lines:
        _, _, _, length, *_ = line.split()
        count, odd = divmod(int(length), 2)
        assert not odd and 0 < count <= MAX_SLICE and done+count <= pairs
        result = 2*count, *WORDS, *state(W, PAST+done+count)
        assert line == record(done, result).encode("ascii")
        done += count
        pages += count//8192
        vectors += count%8192//256
        tail += count%256
    assert done and (partial or done == pairs)
    assert 8192*pages+256*vectors+tail == done
    return done, pages, vectors, tail


def execute(exe, pairs, jobs, size, prefix=None):
    assert 0 < pairs <= LEFT and 0 < size <= MAX_SLICE and jobs > 0
    entry()
    done = 0
    if prefix is not None:
        with prefix.open("rb") as saved:
            done = receipts(saved, pairs, partial=True)[0]

    def slice_at(offset):
        result = run(exe, W, PAST+offset, min(size, pairs-offset))
        return record(offset, result)

    with ThreadPoolExecutor(jobs) as pool:
        for row in pool.map(slice_at, range(done, pairs, size)):
            print(row, end="", flush=True)


def trim(line, pairs, traces):
    """Cut only the initial alternating run of the first outside gap."""
    assert 0 < pairs <= LEFT
    a, b, name, body = line.decode("ascii").split(" ", 3)
    assert (int(a), int(b), name) == (START, RIGHT, "outside")
    first, rest = body.split(" ", 1)
    assert first == f"P39,8,{LEFT}"
    cut = START+2*pairs
    if pairs < LEFT:
        rest = f"P39,8,{LEFT-pairs} " + rest
    pieces = []
    for token in rest.split():
        assert token.startswith("P")
        pieces.append(tuple(map(int, token[1:].split(","))))
    for trace in traces:
        assert indexed_match(trace, START, cut, [(*WORDS, pairs)])
        assert indexed_match(trace, cut, RIGHT, pieces)
    return f"{cut} {RIGHT} outside {rest}".encode("ascii")


def reconcile(lines, expected, pairs, traces):
    """Hash the original and shortened complements at both stopping points."""
    old, new = sha256(), sha256()
    previous = -1
    before = after = 0
    stops = []
    for i, line in enumerate(lines, 1):
        assert line.endswith(b"\n")
        updated = trim(line, pairs, traces) if i == 1 else line
        old.update(line)
        new.update(updated)
        a, b = map(int, line.split(b" ", 2)[:2])
        x, y = map(int, updated.split(b" ", 2)[:2])
        assert previous < a <= x < y == b
        previous = b
        before += b-a
        after += y-x
        assert len(stops) < len(expected)
        n, count, digest = expected[len(stops)]
        if i == n:
            assert old.hexdigest() == digest
            limit = traces[len(stops)].steps
            assert b <= limit and limit-before == count
            assert limit-after == count+2*pairs
            stops.append((limit-after, n, new.hexdigest()))
    assert len(stops) == len(expected) == 2
    return stops


def audit(stream, log, checkpoint, pairs):
    entry()
    with log.open("rb") as lines:
        counts = receipts(lines, pairs)
    traces = [paired_index(full) for full in (False, True)]
    with stream.open("rb") as lines:
        stops = reconcile(lines, BASES[checkpoint], pairs, traces)
    print("Pairs, pages, further vectors and bits", *counts)
    print("Added", 2*pairs, "first remaining gap", START+2*pairs, RIGHT)
    for terms, (distinct, gaps, digest) in zip((2, 49), stops, strict=True):
        print("Terms", terms, "distinct", distinct, "gaps", gaps, "SHA-256", digest)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = ArgumentParser()
    commands = parser.add_subparsers(dest="command", required=True)
    launch = commands.add_parser("run")
    launch.add_argument("exe", type=Path)
    launch.add_argument("--pairs", type=int, required=True)
    launch.add_argument("--jobs", type=int, default=1)
    launch.add_argument("--slice-pairs", type=int, default=2**40)
    launch.add_argument("--after-prefix", type=Path)
    check = commands.add_parser("audit")
    check.add_argument("stream", type=Path)
    check.add_argument("log", type=Path)
    check.add_argument("--pairs", type=int, required=True)
    check.add_argument("--checkpoint", type=int, choices=sorted(BASES), required=True)
    args = parser.parse_args()
    if args.command == "run":
        execute(args.exe.resolve(), args.pairs, args.jobs, args.slice_pairs, args.after_prefix)
    else:
        audit(args.stream, args.log, args.checkpoint, args.pairs)
