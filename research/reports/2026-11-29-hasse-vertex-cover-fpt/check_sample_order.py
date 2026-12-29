"""Compare the saved mixed stream with every cut of the unit packets.

For a unit strip all masks except the low divisor bit vanish. Both
representations therefore reduce to sequences of repeated constant
rows with at most two partial rows. Equality after coalescing adjacent
identical rows checks the entire sequence without expanding a scan.
"""
from check_affine import W
from check_column_index import Columns
from check_div_receipts import coordinates
from check_gap_partition import cuts
from check_order_words import mask_word, segments, tile_word
from check_scan_interiors import append
from check_tile_slices import crop
from check_unit_packets import verify


def tiles(body, start, a, w):
    pos = a-start
    for size, data, get in segments(body):
        if get is mask_word:
            div, width, y, i, count, bit, shifted, old, new = data
            assert (div, width, y, bit, shifted, old, new) == (True, w, 1, 0, False, 0, 0)
            assert pos == i*(4*w+5) and i+count <= w-1
            # Each scan has only two constant pieces. Separate
            # column zero, which occurs last on the rewinds.
            lengths = [1, 1, w-1, 1, w-1, 1, 1, 1, w-1, 1, w-1, 1, 1]
            bands, at = [], 0
            for length in lengths:
                z = get(data, at)
                assert get(data, at+length-1) == z
                bands.append((z, length, 0))
                at += length
            assert at*count == size
            yield count, bands
        elif get is tile_word:
            stride, bands = data
            yield size//stride, bands
        else:
            z, second = data
            assert z == second
            yield 1, [(z, size, 0)]
        pos += size


def coalesce(pieces):
    groups = []
    for n, bands in pieces:
        row = []
        for z, length, slope in bands:
            assert not slope
            append(row, z, length)
        if groups and groups[-1][1] == row:
            n += groups.pop()[0]
        groups.append((n, row))
    return groups


def expected():
    c = Columns(True, W, 1, 1)
    units = verify(c)
    for k in range(49):
        _, first, end, start, *_ = coordinates(k)
        for kind, a, b in sorted(cuts(start, c, first-1), key=lambda r: r[1]):
            if (a, b) != (first, end):
                yield a, b, "sample-"+kind, start, crop(units, a-start, b-start)


def check(lines, remove=frozenset()):
    if not __debug__:
        raise RuntimeError("enable assertions")
    def selected():
        for line in lines:
            left, right, kind, body = line.split(" ", 3)
            if kind.startswith("sample-"):
                yield int(left), int(right), kind, body

    def required():
        pending = set(remove)
        for row in expected():
            if row[:2] in pending:
                assert row[2] == "sample-interior"
                pending.remove(row[:2])
            else:
                yield row
        assert not pending

    gaps = steps = 0
    for (a, b, kind, start, parts), (x, y, tag, body) in zip(required(), selected(), strict=True):
        assert (x, y, tag) == (a, b, kind)
        assert coalesce(tiles(body, start, a, W)) == coalesce(parts), (a, b)
        gaps += 1
        steps += b-a
    assert gaps+len(remove) == 980
    return gaps, steps


if __name__ == "__main__":
    from argparse import ArgumentParser
    from pathlib import Path
    parser = ArgumentParser()
    parser.add_argument("stream", type=Path, help="file saved by check_gap_order.py --end 49 --save")
    with parser.parse_args().stream.open(encoding="ascii") as source:
        print("Unit gaps and positions in matching ordered rows", *check(source))
