"""Check the first full row of every indexed arithmetic pass.

Supply its words from the position index to a separate six-tape reader.
Issue the low end in 1,024-column blocks, with enough blocks to include
every significant operand bit. Only the two long interiors per scan
pair have multiplicity above one. Count those separately.
"""
from functools import lru_cache
from itertools import groupby

from check_affine import START, W, packed, seed
from check_guided import check_row
from check_last_rows import significant
from check_paired_index import paired_index


def first_row(start, c, block=1024):
    w = c.w
    low = ((significant(c.y)+4+block-1)//block)*block
    flat = w-low-4
    assert flat > 1 and significant(c.x) < w
    assert not c.div or c.x == c.y > 0
    bands = []
    fields = ["PairedFirst", start, low]
    offset = 0

    def issued(n):
        nonlocal offset
        words = [c.word(j) for j in range(offset, offset+n)]
        bands.extend((z, 1, 0) for z in words)
        fields.append(",".join(f"{z}*{sum(1 for _ in g)}" for z, g in groupby(words)))
        offset += n

    def middle():
        nonlocal offset
        z = c.word(offset)
        assert z == c.word(offset+flat-1)
        bands.append((z, flat, 0))
        fields.append(z)
        offset += flat

    issued(1)
    pairs = 2 if c.div else 1
    for _ in range(pairs):
        issued(low)
        middle()
        issued(9)
        middle()
        issued(low+1)
    assert offset == c.stride
    pc, end = check_row(c.div, seed(c.x, c.y, w), bands, 0)
    assert pc == START
    # The high factor bit is one precisely for a negative factor.
    # A zero dividend prefix writes a zero to the quotient.
    assert end == (packed(c.x, w-1)[::-1], packed(c.y, w),
                   packed(c.y if c.x < 0 else 0, w), (), (), packed(0, 1) if c.div else ())
    grouped = 2*pairs*flat
    count = sum(n == 1 for _, n, _ in bands)
    assert count + grouped == offset and count == 1+pairs*(2*low+10)
    return " ".join(map(str, fields))+".", count, grouped


@lru_cache(maxsize=2)
def rows(full):
    if not __debug__:
        raise RuntimeError("enable assertions")
    data = []
    for start, c in paired_index(full).column_passes():
        assert c.w == W
        data.append(first_row(start, c))
    assert len(data) == (4999 if full else 251)
    return tuple(data)


def predictions(full):
    for line, _, _ in rows(full):
        yield line


def coverage(full):
    """Exclude earlier event hits, literal windows, probes and last rows."""
    from bisect import bisect_left
    from check_paired_events import observation
    from check_paired_scans import APPROACH, observations

    events, _, _, spans = observation(full)
    earliest = {}
    for pos, _, _, _, start, *_ in observations(full):
        earliest.setdefault(start, pos-APPROACH)
    total = grouped = stop = 0
    for (start, c), (_, n, m) in zip(paired_index(full).column_passes(), rows(full), strict=True):
        end = start+c.stride
        assert stop <= start and end <= earliest.pop(start) < start+(W-1)*c.stride
        assert all(a+size <= start or end <= a for a, size in spans)
        assert bisect_left(events, (start,)) == bisect_left(events, (end,))
        total += n
        grouped += m
        stop = start+c.steps
    assert not earliest
    return total, grouped


if __name__ == "__main__":
    for full in (False, True):
        print("First rows, additional positions, grouped steps", len(rows(full)), *coverage(full), flush=True)
    assert rows(True)[:251] == rows(False)
