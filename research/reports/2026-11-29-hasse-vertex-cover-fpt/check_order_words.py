"""Random access to a gap receipt, with no tape index or factor input.

A receipt is a sequence of tokens separated by spaces. P repeats one
word or an ordered pair, T repeats an affine row, M supplies an ordered
strip of accumulator masks. Offsets are relative to the gap start.
"""
from check_fringe_order import _rows
from check_paired_columns import COLUMNS


def mask_word(row, j):
    div, w, y, i, n, bit, shifted, old, new = row
    stride = 1+(4 if div else 2)*(w+1)
    delta, offset = divmod(j, stride)
    assert 0 <= delta < n
    if not offset:
        return 6+bit
    scan, col = divmod(offset-1, w+1)
    if col == w:
        # The masks describe proper prefixes of an equal-operand division.
        return 28 if div and scan == 0 else 5
    back = scan % 2
    k = w-1-col if back else col
    split = i+delta

    def digit(low, shift):
        if shifted and k >= shift:
            return (((low >> shift)+y) >> (k-shift)) & 1
        return (low >> k) & 1

    a = digit(old, split)
    b = a if div and scan < 2 else digit(new, split+1)
    return COLUMNS[4*((y >> k) & 1)+2*a+b][back]


def tile_word(row, j):
    stride, bands = row
    i, col = divmod(j, stride)
    for z, a, d in bands:
        size = a+i*d
        if col < size:
            return z
        col -= size
    raise AssertionError("short row")


def segments(body):
    for token in body.split():
        tag, data = token[0], token[1:]
        if tag == "P":
            z, w, n = map(int, data.split(","))
            assert z > 0 and w >= 0 and n > 0
            yield n*(2 if w else 1), (z, w or z), lambda pair, j: pair[j % 2]
        elif tag == "T":
            count, raw = data.split(":")
            n = int(count)
            bands = [tuple(map(int, b.replace("*", "/").split("/"))) for b in raw.split(",")]
            assert n > 0 and all(z > 0 and min(a, a+(n-1)*d) > 0 for z, a, d in bands)
            assert not sum(d for _, _, d in bands)
            stride = sum(a for _, a, _ in bands)
            yield n*stride, (stride, bands), tile_word
        else:
            assert tag == "M"
            for row in _rows(data):
                div, w, _, _, n, *_ = row
                yield n*(1+(4 if div else 2)*(w+1)), row, mask_word


def read(body, length, offsets):
    """Decode any sorted list of offsets in one traversal of the tokens."""
    pos = 0
    out = []
    assert list(offsets) == sorted(offsets) and (not offsets or offsets[0] >= 0)
    for size, data, get in segments(body):
        while len(out) < len(offsets) and offsets[len(out)] < pos+size:
            out.append(get(data, offsets[len(out)]-pos))
        pos += size
    assert pos == length
    return out+[None]*(len(offsets)-len(out))


def samples(body, a, b, word):
    """Include the exclusive endpoint and both sides of the joins at mask strips."""
    n = b-a
    offsets = {0, n//3, n//2, 2*n//3, n-1, n}
    if "M" in body:
        pos = 0
        for token in body.split():
            stop = pos+sum(size for size, _, _ in segments(token))
            offsets.update((pos, (pos+stop)//2, stop-1))
            pos = stop
    js = sorted(offsets)
    words = read(body, n, js)
    assert words == [word(a+j) for j in js[:-1]]+[None], (a, b)
    return len(js)-1
