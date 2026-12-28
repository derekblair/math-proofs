"""Reissue each penultimate arithmetic row and join all six tapes to the last.

The position index supplies the action words. A separate reader checks
them from a calculated prefix, including the two high product bits that
can differ from sign extension when the factor is negative.
"""
from bisect import bisect_left
from functools import lru_cache

from check_affine import START, W, packed
from check_guided import check_row
from check_last_rows import row_start as last_start, significant
from check_paired_events import SELECTED
from check_paired_index import paired_index


def before_padding(tape, width):
    """Count bits below the first block longer than half the live width."""
    offset = 0
    for _, n, _ in tape:
        if n > width//2:
            return offset
        offset += n
    raise AssertionError("missing sign padding")


def row_start(c):
    w, x, y = c.w, c.x, c.y
    assert significant(x) < w
    if c.div:
        assert x == y > 0
        d = x >> 2
        acc, q = packed(d, w), packed(0, w-2)
    else:
        # The unsigned prefix is x >> 2 plus 2**(w-2) for negative x.
        # The added term only changes the two highest product bits.
        d = (x >> 2)*y
        lower = packed(d, w-2)
        upper = packed(-int(d < 0) + (y if x < 0 else 0), 2)
        b, n, _ = lower[-1]
        if b == upper[0][0]:
            acc = lower[:-1] + ((b, n+upper[0][1], 0),) + upper[1:]
        else:
            acc = lower + upper
        q = ()
    operand = packed(y, w)
    low = max(before_padding(operand, w), before_padding(acc, w))+4
    assert low == max(significant(y), significant(d))+4
    assert low+4 < w and low <= 65536
    return low, (packed(x, 2)[::-1], operand, acc, (), (), q)


def penultimate_row(start, c):
    low, src = row_start(c)
    base = (c.w-2)*c.stride
    pos, flat = base, c.w-low-4
    fields = ["PairedPenult", start, start+base, low]
    bands = []

    def issue(n):
        nonlocal pos
        words = [c.word(j) for j in range(pos, pos+n)]
        bands.extend((z, 1, 0) for z in words)
        fields.append(",".join(map(str, words)))
        pos += n

    def middle():
        nonlocal pos
        z = c.word(pos)
        assert z == c.word(pos+flat-1)
        fields.append(z)
        bands.append((z, flat, 0))
        pos += flat

    issue(1)
    pairs = 2 if c.div else 1
    for _ in range(pairs):
        issue(low)
        middle()
        issue(9)
        middle()
        issue(low+1)
    assert pos == (c.w-1)*c.stride
    assert not SELECTED.intersection(z for z, _, _ in bands)
    assert check_row(c.div, src, bands, 0) == (START, last_start(c)[2])
    count, grouped = 1+pairs*(2*low+10), 2*pairs*flat
    assert count == sum(n == 1 for _, n, _ in bands) and count+grouped == c.stride
    return " ".join(map(str, fields))+".", count, grouped


@lru_cache(maxsize=2)
def rows(full):
    if not __debug__:
        raise RuntimeError("enable assertions")
    data = []
    for start, c in paired_index(full).column_passes():
        assert c.w == W
        data.append(penultimate_row(start, c))
    assert len(data) == (4999 if full else 251)
    return tuple(data)


def predictions(full):
    for line, _, _ in rows(full):
        yield line


def coverage(full):
    """Count only new individual positions. Exclude every earlier window."""
    from check_paired_events import observation
    from check_paired_scans import LOOKAHEAD, observations

    events, _, _, spans = observation(full)
    passes = dict(paired_index(full).column_passes())
    ends = {}
    for pos, _, _, fail, start, *_ in observations(full):
        assert start+passes[start].stride <= pos-LOOKAHEAD < fail
        ends[start] = max(ends.get(start, 0), fail+9)
    total = grouped = stop = 0
    for (start, c), (_, n, m) in zip(passes.items(), rows(full), strict=True):
        a, b = start+(W-2)*c.stride, start+(W-1)*c.stride
        assert stop <= start and ends.pop(start) <= a < b
        assert all(j+size <= a or b <= j for j, size in spans)
        assert bisect_left(events, (a,)) == bisect_left(events, (b,))
        total += n
        grouped += m
        stop = start+c.steps
    assert not ends
    return total, grouped


def dense_check():
    """Compare the input tapes and every action against uninterrupted execution."""
    from check_affine import expand, row, seed
    from check_column_index import Columns

    cases = steps = 0
    for w in (24, 33):
        products = [(False, x, y) for x in range(-7, 8) for y in range(-7, 8)]
        for div, x, y in products + [(True, x, x) for x in range(1, 8)]:
            c = Columns(div, w, x, y)
            s = seed(x, y, w)
            for _ in range(w-2):
                s, _ = row(div, s, dense=True)
            assert s == row_start(c)[1]
            t, bands = row(div, s, dense=True)
            assert t == last_start(c)[2]
            line, count, grouped = penultimate_row(123, c)
            name, start, pos, low, dispatch, *fields = line.removesuffix(".").split()
            assert name == "PairedPenult" and int(start) == 123
            assert int(pos) == 123+(w-2)*c.stride and len(fields) == (10 if div else 5)
            words = [int(dispatch)]
            for j, token in enumerate(fields):
                if j % 5 in (1, 3):
                    words.extend([int(token)]*(w-int(low)-4))
                else:
                    words.extend(map(int, token.split(",")))
            assert len(words) == count+grouped == c.stride
            assert words == expand([(1, bands)])
            cases += 1
            steps += len(words)
    return cases, steps


if __name__ == "__main__":
    print("Dense cases and steps", dense_check(), flush=True)
    for full in (False, True):
        print("Halt" if full else "Two terms", len(rows(full)), coverage(full), flush=True)
    assert rows(True)[:251] == rows(False)
