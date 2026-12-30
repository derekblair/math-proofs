"""Continue after the last transfer/push pair of the first zeroWord.

Run the two restores and the second zeroWord in bounded native slices.
Use --stop for an exclusive absolute clock and --after-prefix to emit
only missing rows. Keep the original execution evidence and concatenate
the prefix and suffix before auditing. A matching log checks consistency
but cannot establish that any native process ran.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
import subprocess

from check_packed import Marks
from check_zero_pairs import LEFT, MAX_SLICE, RIGHT, START, W, WORDS, run as run_pairs
from check_zero_prefix import Witness, primitive, program, seq

ORIGIN = START+2*LEFT
KEYS = ("pw", "base", "z", "one")


@lru_cache(None)
def instructions():
    """Check the second loop under the register renaming z ↦ one."""
    _, _, sample, *_ = seq(program())
    _, zero, restore, again, back, drop, push, *_ = seq(sample[2])
    assert (".seq", zero, restore) == primitive("zeroWord", "pw", "base", "z")
    assert (".seq", again, back) == primitive("zeroWord", "pw", "base", "one")
    assert zero[1] == again[1] and restore == back
    assert zero[2] == primitive("put", "z", False)
    assert again[2] == primitive("put", "one", False)
    assert drop == primitive("drop", "one") and push == primitive("put", "one", True)
    return zero[1], restore[1], restore[1], again[1], again[1], back[1], back[1], drop[1]


@dataclass(frozen=True)
class Span:
    phase: int
    width: int
    start: int
    words: tuple
    count: int

    @property
    def end(self):
        return self.start+self.count*len(self.words)

    def heights(self, j):
        """The four tapes touched in this interval, including the saved z."""
        assert 0 <= j <= self.count
        w = self.width
        return ((0,w,w,0), (j,w-j,w,0), (w,0,w,0), (w-j,j,w,j),
                (0,w,w,w), (j,w-j,w,w), (w,0,w,w), (w,0,w,w-j))[self.phase]

    def offset(self, clock):
        assert self.start <= clock <= self.end
        j, r = divmod(clock-self.start, len(self.words))
        assert not r, "stop between the transfer and the push"
        return j


def route(width):
    assert width > 0
    pos = ORIGIN
    state = (0,width,width,0)
    for i, words in enumerate(((5,), (39,), (5,), WORDS, (5,), (39,), (5,), (6,))):
        span = Span(i, width, pos, words, width if i in (1,3,5) else 1)
        assert span.heights(0) == state
        yield span
        pos, state = span.end, span.heights(span.count)
    assert pos == ORIGIN+4*width+5 and state == (width,0,width,width-1)
    assert width != W or pos == RIGHT


class Zeros(Marks):
    def pop(self):
        assert self.count > 0
        self.count -= 1
        return False

    def append(self, bit):
        assert bit is False
        self.count += 1


def boundary(span):
    """Issue the actual empty test or single false-bit drop."""
    m = Witness([])
    for key, count in zip(KEYS, span.heights(0), strict=True):
        m.stacks[key] = (Marks if key in ("pw", "base") else Zeros)(count)
    branch = m.issue(instructions()[span.phase])
    assert branch is (None if span.phase == 7 else False)
    assert m.clock == 1 and tuple(m.codes) == span.words
    return tuple(m.stacks[key].count for key in KEYS)


def restore_request(span, first, n, fault=-1):
    assert span.phase in (1,5) and 0 <= first < first+n <= span.count and n <= MAX_SLICE
    op, src, branches = instructions()[span.phase]
    put, dst, bit, jump = branches[True]
    assert (op, put, bit, jump) == (".take", ".put", "b", (".jump", True))
    pw, base, _, _ = span.heights(first)
    return (f"{span.width} {first} {n}\n{pw} {base}\n"
            f"{KEYS.index(src)} {KEYS.index(dst)} 1 {int(jump[1])} {span.words[0]}\n{fault}\n")


def line(span, a, b, heights):
    return "ZeroFinish " + " ".join(map(str, (span.phase, a, b, *span.words, *heights))) + "\n"


def native(restore, pairs, item):
    span, a, b = item
    first, end = span.offset(a), span.offset(b)
    n = end-first
    _, _, z, one = span.heights(first)
    if span.phase == 3:
        # The two zeroWord bodies agree after identifying local Z with one.
        instructions()
        steps, test, push, pc, pw, base, written = run_pairs(pairs, span.width, first, n)
        assert steps == b-a and (test, push) == span.words and pc == 0
        final = pw, base, z, written
    elif span.phase in (1,5):
        data = restore_request(span, first, n)
        out = subprocess.check_output([restore], input=data, text=True)
        steps, word, pw, base = map(int, out.split())
        assert steps == b-a and (word,) == span.words
        final = pw, base, z, one
    else:
        assert n == 1
        final = boundary(span)
    assert final == span.heights(end)
    return line(span, a, b, final)


def slices(width, first, stop, size):
    assert ORIGIN <= first <= stop <= ORIGIN+4*width+5 and 0 < size <= MAX_SLICE
    for span in route(width):
        a, b = max(first, span.start), min(stop, span.end)
        if a < b:
            span.offset(a)
            span.offset(b)
            stride = len(span.words)*size
            for lo in range(a, b, stride):
                yield span, lo, min(lo+stride, b)


def receipts(lines, width):
    """Accept a nonempty chronological prefix with any legal slice lengths."""
    spans = list(route(width))
    pos = ORIGIN
    units = [[0]*4 for _ in spans]
    for raw in lines:
        _, i, a, b, *_ = raw.split()
        i, a, b = int(i), int(a), int(b)
        assert 0 <= i < len(spans) and pos == a < b
        span = spans[i]
        lo, hi = span.offset(a), span.offset(b)
        assert hi-lo <= MAX_SLICE
        assert line(span, a, b, span.heights(hi)).encode("ascii") == raw
        n = hi-lo
        units[i][0] += n
        units[i][1] += n//8192
        units[i][2] += n%8192//256
        units[i][3] += n%256
        pos = b
    assert pos > ORIGIN
    assert sum(u[0]*len(s.words) for u,s in zip(units, spans, strict=True)) == pos-ORIGIN
    assert all(n == p*8192+v*256+r for n,p,v,r in units)
    return pos, units


def execute(restore, pairs, jobs, size, stop, prefix):
    instructions()
    assert ORIGIN < stop <= RIGHT and jobs > 0
    next(span for span in route(W) if span.start < stop <= span.end).offset(stop)
    first = ORIGIN
    if prefix:
        with prefix.open("rb") as saved:
            first, _ = receipts(saved, W)
    with ThreadPoolExecutor(jobs) as pool:
        items = slices(W, first, stop, size)
        for row in pool.map(lambda item: native(restore, pairs, item), items):
            print(row, end="", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = ArgumentParser()
    commands = parser.add_subparsers(dest="command", required=True)
    launch = commands.add_parser("run")
    launch.add_argument("restore", type=Path)
    launch.add_argument("pairs", type=Path)
    launch.add_argument("--jobs", type=int, default=1)
    launch.add_argument("--slice-size", type=int, default=2**41)
    launch.add_argument("--stop", type=int, default=RIGHT)
    launch.add_argument("--after-prefix", type=Path)
    args = parser.parse_args()
    execute(args.restore.resolve(), args.pairs.resolve(), args.jobs, args.slice_size,
            args.stop, args.after_prefix)
