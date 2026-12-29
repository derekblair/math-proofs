"""One checked affine cycle across the probes of each arithmetic pass.

Start and stop inside the sign extension of the factor. For a negative
factor the accumulator has a moving high part. Check the whole family
on six tapes, including bands whose sizes change in opposite directions.
These calculations do not issue instructions individually.
"""
from functools import lru_cache

from check_affine import START, W, at, row
from check_guided import check_row
from check_paired_index import paired_index
from check_scan_interiors import append, arithmetic
from check_scan_replay import row_start

MARGIN = 16384


def indexed(c, i):
    """Independent arithmetic run cuts at a particular row."""
    w = c.w
    runs = [(6+((c.x >> (w-1-i)) & 1), 1)]
    for scan in range(4 if c.div else 2):
        for z, n in arithmetic(c, i, scan, 0, w):
            append(runs, z, n)
        # The high dividend prefix is zero throughout the family.
        append(runs, 28 if c.div and scan == 0 else 5, 1)
    return runs


def line_at(c, first, count):
    """Fit a candidate from consecutive dispatches. Check both ends."""
    assert 1 <= first and 2 <= count and first+count < c.w
    a, b = (row_start(c, i) for i in (first, first+1))
    line = tuple(tuple((bit, u, v-u) for (bit, u, _), (_, v, _) in zip(s, t, strict=True))
                 for s, t in zip(a, b, strict=True))
    for j in (0, 1, count-1, count):
        assert at(line, j) == row_start(c, first+j)
    return line


def validate(c, first, count, bands):
    """Re-read every band, requiring the exact next file as an affine identity."""
    line = line_at(c, first, count)
    label, end = check_row(c.div, line, bands, count-1)
    assert label == START and end == at(line, 1, False)
    assert sum(a for _, a, _ in bands) == c.stride and sum(d for _, _, d in bands) == 0
    for j in (0, count-1):
        runs = []
        for z, a, d in bands:
            append(runs, z, a+j*d)
        assert runs == indexed(c, first+j)


def cycle(c, margin=MARGIN):
    assert margin > max(c.x.bit_length(), c.y.bit_length())+2
    count = c.w-2*margin
    line = line_at(c, margin, count)
    end, bands = row(c.div, line, count-1)
    assert end == at(line, 1, False)
    validate(c, margin, count, bands)
    return tuple(bands)


@lru_cache(maxsize=2)
def records(full):
    if not __debug__:
        raise RuntimeError("enable assertions")
    rows = []
    pos = W*W//3+W//5
    for start, c in paired_index(full).column_passes():
        assert c.w == W
        lo = start+MARGIN*c.stride
        hi = start+(W-MARGIN)*c.stride
        scans = 4 if c.div else 2
        assert lo < pos-4096 and pos+(scans-1)*W*W+W+4097 < hi
        rows.append((start, lo, hi, cycle(c)))
        pos += scans*W*W
    assert len(rows) == (4999 if full else 251)
    return tuple(rows)


def predictions(full):
    for start, lo, hi, bands in records(full):
        body = ",".join(f"{z}*{a}/{d}" for z, a, d in bands)
        yield f"PairedMiddle {start} {lo} {hi} {W-2*MARGIN} {body}."


if __name__ == "__main__":
    for full in (False, True):
        group = records(full)
        varying = sum(any(d for _, _, d in bs) for _, _, _, bs in group)
        print("Terms, cycles, varying, bands, maximum, steps", 49 if full else 2, len(group),
              varying, sum(len(bs) for _, _, _, bs in group),
              max(len(bs) for _, _, _, bs in group), sum(b-a for _, a, b, _ in group), flush=True)
    assert records(False) == records(True)[:251]
