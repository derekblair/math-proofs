"""Individual checks inside the last division, after the two-term stop.

The forward scans have passed the significant digits. Each rewind
has a short nonconstant suffix. Leave one zero in front of that
suffix so each native request ends strictly inside both source runs.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from math import factorial, prod
from pathlib import Path

from check_affine import START, W, band, column
from check_affine_focus import literal, seek
from check_column_index import Columns
from check_div_gaps import run, state
from check_paired_scans import RADIUS
from check_scan_replay import row_start

ENTRY = 54784312224218839120425885034145560
VALUE = prod(factorial(i)**2 for i in range(49))
FINAL = Columns(True, W, VALUE, VALUE)
BITS = VALUE.bit_length()
PARTS = 56


@dataclass(frozen=True)
class Probe:
    p: int
    row: int
    scan: int
    base: int
    left: int
    split: int
    right: int

    def cut(self, j):
        assert 0 <= j <= PARTS
        return self.left + (self.split-self.left)*j//PARTS

    def shape(self, pos):
        """Height and leading zeros from division by the same positive word."""
        assert self.left <= pos <= self.split
        f = W-self.row-1
        col = pos-self.base
        h = col if self.scan % 2 else W-col
        t = W-h
        q = self.row+int(self.scan != 0)
        assert f > BITS and t > BITS and h > 0
        return f, f-BITS, h, h, h, h, t, t-BITS, t, t, q, q


def probe(k):
    assert 0 <= k < 4
    p = 10094+k
    left = W*W//3 + W//5 + p*W*W + 1
    row, offset = divmod(left-ENTRY, FINAL.stride)
    scan, col = divmod(offset-1, W+1)
    assert 0 < row < W-BITS-1 and scan == (2, 1, 0, 3)[k]
    base = left-col
    right = base+W-RADIUS
    split = base+W-BITS-1 if scan % 2 else right
    assert BITS < col and left+PARTS <= split <= right
    return Probe(p, row, scan, base, left, split, right)


def requests(r):
    """Keep all six live tapes across the cuts and compare the closed form."""
    start, initial, _ = band(True, START, row_start(FINAL, r.row), 0, dense=True)
    skip = r.scan*(W+1) + r.left-r.base
    pc, origin, spare = seek(True, start, initial, skip)
    assert not spare and pc == (("cmp", 0, 0, 0), ("restore", 0, 0),
                                ("sub", 0, 0, 0), ("restore",))[r.scan]
    tapes = origin
    for j in range(PARTS):
        left, right = r.cut(j), r.cut(j+1)
        n = right-left
        target, reads, writes = column(True, pc, tapes)
        assert target == pc and all(bit == 0 for _, bit in writes)
        assert all(tapes[i][0][0] == 0 and tapes[i][0][1] > n for i in reads)
        before = tuple(state(tapes))
        assert before == r.shape(left)
        data = (n, r.scan, *reads, *(i for i, _ in writes), 793, *before, -1, -1)
        target, tapes, spare = seek(True, pc, tapes, n)
        after = tuple(state(tapes))
        assert not spare and target == pc and after == r.shape(right)
        assert (target, tapes, spare) == seek(True, pc, origin, right-r.left)
        yield (r.p, j, left, right), " ".join(map(str, data))+"\n", (n, r.scan, 793, *after)
    # Match the actual entry used by suffix(), including nonzero lower digits.
    assert (pc, tapes, 0) == seek(True, start, initial, skip+r.split-r.left)


def suffix(r):
    """Reissue every remaining bit, checking indexed words and the final state."""
    pc, tapes, _ = band(True, START, row_start(FINAL, r.row), 0, dense=True)
    skip = r.scan*(W+1) + r.split-r.base
    label, cut, spare = seek(True, pc, tapes, skip)
    assert not spare and tuple(state(cut)) == r.shape(r.split)
    size = r.right-r.split
    expected = seek(True, pc, tapes, skip+size)
    words = []
    for pos, (z, label, cut) in zip(range(r.split, r.right),
                                    literal(True, label, cut, size), strict=True):
        assert z == FINAL.word(pos-ENTRY)
        digit = (VALUE >> (W-1-(pos-r.base))) & 1
        assert z == 793+130*digit
        words.append(z)
    assert (label, cut, 0) == expected
    return words


def predictions(full):
    """Grouped cut predictions. These lines are never native receipts."""
    if full:
        for k in range(4):
            r = probe(k)
            for j in range(PARTS+1):
                pos = r.cut(j)
                fields = ",".join(map(str, r.shape(pos)))
                yield f"PairedFinalCut {r.p} {j} {pos} {fields}."


def tails(full):
    if full:
        for k in range(4):
            r = probe(k)
            words = ",".join(map(str, suffix(r)))
            yield f"PairedFinalTail {r.p} {r.split} {r.right} [{words}]."


def batches(full):
    """Count all final gaps from the independent decomposition by column pass."""
    from check_gap_partition import cuts

    if full:
        rows = sorted(cuts(ENTRY, FINAL, probe(0).left-1), key=lambda x: x[1])
        assert len(rows) == 21
        spans = [(a, b) for kind, a, b in rows if kind == "interior"]
        assert spans == [(probe(k).left, probe(k).right) for k in range(4)]
        for n in range(5):
            selected = set(spans[:n])
            size = sum(b-a for a, b in selected)
            kept = [b-a for _, a, b in rows if (a, b) not in selected]
            yield f"PairedFinalBatch {n} {size} {len(kept)} {sum(kept)}."


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = ArgumentParser()
    parser.add_argument("exe", type=Path)
    parser.add_argument("--first", type=int, default=0)
    parser.add_argument("--end", type=int, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    assert 0 <= args.first < args.end <= 4
    with ThreadPoolExecutor(args.jobs) as pool:
        for k in range(args.first, args.end):
            r = probe(k)
            for line in pool.map(lambda item: run(args.exe.resolve(), item), requests(r)):
                print(line, flush=True)
            words = suffix(r)
            print("Suffix", r.p, r.split, r.right, *words, flush=True)
