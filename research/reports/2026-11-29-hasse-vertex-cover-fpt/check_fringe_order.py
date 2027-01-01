"""Ordered masks for the complete rows on either side of a middle cycle.

A header stores operation, width, operand and first row. Each block stores
a row count, a shift flag, the initial signed accumulator and a string of
digits. A digit gives the dispatch bit and the increment to twice the old
mask. The increment is zero or the operand (one for division). A single
digit for multiple rows repeats a stationary pair of masks. For a shifted
block, add y*2^i to the old and y*2^(i+1) to the new mask at row i.
Only the operand and initial masks use hexadecimal. The representation
does not need the factor or a copy of the arithmetic index to decode.
"""
from collections import Counter
from dataclasses import dataclass

from check_column_fringes import fringes as frequencies
from check_column_runs import whole
from check_paired_columns import COLUMNS, add_masks, deposit
from check_word_runs import Runs, changes, literal


@dataclass(frozen=True)
class Fringe:
    runs: Runs
    hist: Counter
    families: int
    singles: int
    text: str

    def encode(self):
        return self.text


def _block(c, lo, hi, shifted, repeat):
    """Derive the mask differences from the arithmetic prefixes."""
    assert lo < hi
    x, y = c.x, c.y

    def mask(i):
        p = x >> (c.w-i)
        if c.div:
            assert 0 <= p < y
            return p
        if x < 0 and not shifted:
            assert i <= y.bit_length()+2
            p += 1 << i
        return p*y

    old = initial = mask(lo)
    digits = []
    for i in range(lo, lo+1 if repeat else hi):
        new = mask(i+1)
        bit = (x >> (c.w-i-1)) & 1
        diff = new-2*old
        assert diff == bit*(1 if c.div else y)
        digits.append(str(2*bit + (diff != 0)))
        old = new
    if repeat:
        # Every remaining dispatch is the same sign bit.
        assert x >> (c.w-hi) == (-1 if x < 0 else 0)
        assert initial == old == mask(hi)
    return f"{hi-lo},{int(shifted)},{initial:x},{''.join(digits)}"


def _rows(text, expand=False):
    """Decode the ordered mask stream. Retain repeated families by default."""
    head, *blocks = text.split(";")
    div, w, y, i = head.split(",")
    div, w, y, i = bool(int(div)), int(w), int(y, 16), int(i)
    for block in blocks:
        n, shifted, initial, digits = block.split(",")
        n, shifted, old = int(n), bool(int(shifted)), int(initial, 16)
        assert 0 < n and len(digits) in (1, n)
        if expand and len(digits) == 1:
            digits *= n
        count = n if len(digits) == 1 else 1
        for digit in digits:
            bit, inc = divmod(int(digit), 2)
            new = 2*old + inc*(1 if div else y)
            assert bit in (0, 1) and inc == (bit and (div or y != 0))
            assert count == 1 or old == new
            yield div, w, y, i, count, bit, shifted, old, new
            old, i = new, i+count


def _moving(bins, w, y, i, n, old, new):
    """Split at i, carrying the signed low part across that boundary."""
    top = y >> i, (old >> i)+y, (new >> i)+2*y
    add_masks(bins, i, y, old, new, n)
    add_masks(bins, w-i, *top, n)
    if n > 1:
        # Each successive shift inserts one low sign digit and removes
        # one high sign digit. No transition is created or lost.
        assert old == new == -y
        assert min(i, w-i-n) >= y.bit_length()+2
        delta = n*(n-1)//2
        add_masks(bins, 1, y >> (i-1), old >> (i-1), new >> (i-1), delta)
        add_masks(bins, 1, *(z >> (w-i-n) for z in top), -delta)
    # Count the adjacencies at the join separately in the two scans.
    b, d, z = ((low >> (i-1) ^ high) & 1 for low, high in zip((y, old, new), top))
    return changes(i, y, old, new) + changes(w-i, *top) + (b | d | z) + (b | z)


def _read(c, lo, hi, blocks, expected):
    text = ";".join([f"{int(c.div)},{c.w},{c.y:x},{lo}", *blocks])
    bins, hist = [0]*8, Counter()
    families = singles = count = 0
    pos = lo
    for div, w, y, i, n, bit, shifted, old, new in _rows(text):
        assert (div, w, y, i) == (c.div, c.w, c.y, pos)
        # Recheck the decoded recurrence, including the dispatch even
        # when y is zero and both choices give the same accumulator.
        p = c.x >> (w-i-n)
        assert n == 1 or p in (0, -1)
        assert bit == (p & 1) and shifted == (c.x < 0 and i >= y.bit_length()+2)
        if c.x < 0 and not shifted:
            assert i+n <= y.bit_length()+2
            p += 1 << (i+n)
        assert new == (p if div else p*y)
        if i == lo:
            first = 6+bit
        families += n > 1
        singles += n == 1
        hist[6+bit] += n
        if shifted:
            assert not div
            diff = _moving(bins, w, y, i, n, old, new)
        else:
            add_masks(bins, w, y, old, new, n)
            diff = changes(w, y, old, new)
            if div:
                # Comparison copies the accumulator. Its failed read
                # writes zero on every proper prefix of this dividend.
                assert 0 <= old <= new < y
                add_masks(bins, w, y, old, old, n)
                diff += changes(w, y, old, old)
        count += n*((9 if div else 5)+diff)
        pos += n
    assert pos == hi and min(bins) >= 0
    deposit(hist, bins)
    hist[5] += (2+c.div)*(hi-lo)
    if c.div:
        hist[28] += hi-lo
    runs = Runs((hi-lo)*c.stride, count, first, 5)
    assert hist == expected and hist.total() == runs.steps
    assert runs == whole(c, lo, hi)
    return Fringe(runs, hist, families, singles, text)


def fringes(c, margin):
    """Return the ordered row strips [1,margin) and [w-margin,w-2)."""
    if not __debug__:
        raise RuntimeError("enable assertions")
    a, b = frequencies(c, margin)
    w, x = c.w, c.x
    left, right = [], []
    if x < 0:
        cut = c.y.bit_length()+2
        left.append(_block(c, 1, cut, False, False))
        tail = max(cut, (~x).bit_length())
    else:
        cut, tail = 1, max(2, x.bit_length())
    left.append(_block(c, cut, margin, x < 0, True))
    right.append(_block(c, w-margin, w-tail, x < 0, True))
    if tail > 2:
        right.append(_block(c, w-tail, w-2, x < 0, False))
    return _read(c, 1, margin, left, a), _read(c, w-margin, w-2, right, b)


def _literal(text):
    """Expand small test widths only, in forward then reverse order."""
    for div, w, y, i, _, bit, shifted, old, new in _rows(text, expand=True):
        assert w <= 128
        if shifted:
            old += y << i
            new += y << (i+1)
        yield 6+bit
        for z, fail in ([(old, 28), (new, 5)] if div else [(new, 5)]):
            pairs = [COLUMNS[((y >> j & 1) << 2) + ((old >> j & 1) << 1) + (z >> j & 1)]
                     for j in range(w)]
            yield from (a for a, _ in pairs)
            yield fail
            yield from (b for _, b in reversed(pairs))
            yield 5


def dense_check():
    """Compare the decoded stream with literal execution on six tapes."""
    from check_affine import expand, run
    from check_column_index import Columns

    cases = steps = 0
    for margin, w in ((6, 13), (9, 24), (13, 33)):
        edge = (1 << (margin-3))-1
        values = sorted(set(range(-7, 8)) | {-edge, 1-edge, edge-1, edge})
        examples = [(False, x, y) for x in values for y in values]
        examples.extend((True, x, x) for x in values if x > 0)
        for div, x, y in examples:
            c = Columns(div, w, x, y)
            words = expand(run(div, w, x, y, dense=True)[1])
            for (lo, hi), side in zip(((1, margin), (w-margin, w-2)), fringes(c, margin), strict=True):
                actual = list(_literal(side.encode()))
                assert actual == words[lo*c.stride:hi*c.stride]
                assert side.runs == literal(actual) and side.hist == Counter(actual)
                steps += len(actual)
            cases += 1
    return cases, steps


if __name__ == "__main__":
    print("Dense cases and fringe positions", dense_check())
