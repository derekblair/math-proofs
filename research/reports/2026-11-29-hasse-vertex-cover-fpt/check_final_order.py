"""Match the ordered final division against its equal positive operands.

Read each token at its own absolute clock. No expansion of a full-width
tape or iteration over the identical high rows is required. This checks
grouped evidence only and never adds positions to the individual union.
"""
from collections import Counter
from functools import lru_cache

from check_affine import W
from check_final_probes import BITS, ENTRY, FINAL, VALUE, probe
from check_gap_partition import cuts
from check_order_words import mask_word, segments, tile_word
from check_scan_interiors import append


@lru_cache(maxsize=1)
def zero_row():
    """One factor zero with zero incoming and outgoing remainder.

    Comparison and subtraction have identical successful columns. The
    failed comparison alone writes a quotient bit. Use the bits of the
    factorial product directly, without column, tile or mask lookup.
    """
    digits = []
    for j in range(BITS):
        append(digits, 923 if VALUE & (1 << j) else 793, 1)
    append(digits, 793, W-BITS)
    row = [(6, 1)]
    for scan in range(4):
        row.extend(reversed(digits) if scan % 2 else digits)
        row.append((5 if scan else 28, 1))
    assert sum(n for _, n in row) == FINAL.stride
    return tuple(row)


def clipped(start, length):
    assert 0 <= start < start+length <= FINAL.stride
    pos = 0
    for z, n in zero_row():
        lo, hi = max(pos, start), min(pos+n, start+length)
        if lo < hi:
            yield z, hi-lo
        pos += n
        if pos >= start+length:
            break


def verify(a, b, kind, body, stats):
    """A stationary tile cannot cross into a nonzero factor prefix."""
    pos = a-ENTRY
    for size, data, get in segments(body):
        i, offset = divmod(pos, FINAL.stride)
        if get is mask_word:
            div, w, y, row, count, bit, shifted, old, new = data
            assert kind == "between" and div and not shifted and offset == 0
            assert (w, y, row) == (W, VALUE, i) and 1 <= i < i+count <= W-2
            # Every proper prefix is strictly smaller than the divisor.
            # Multiple rows are possible only before the first nonzero bit.
            assert size == count*FINAL.stride
            assert count == 1 or i+count <= W-BITS
            assert old == VALUE >> (W-i)
            assert new == VALUE >> (W-i-count)
            assert bit == new & 1 and new == 2*old+bit and new < VALUE
            stats["masks"] += 1
            stats["mask rows"] += count
        elif get is tile_word:
            stride, bands = data
            count = size//stride
            assert kind in ("between", "interior")
            assert count == 1 or (offset == 0 and stride == FINAL.stride)
            assert i+count <= W-BITS
            actual = []
            for z, length, slope in bands:
                assert slope == 0
                append(actual, z, length)
            assert actual == list(clipped(offset, stride))
            stats["tiles"] += 1
            stats["tile runs"] += len(actual)
        else:
            assert kind == "padding" and tuple(data) == (793, 793)
            assert i in (0, W-2, W-1)
            scan, col = divmod(offset-1, W+1)
            assert 0 <= scan < 4 and col+size <= W
            low = W-col-size if scan % 2 else col
            assert low >= BITS
            stats["padding"] += 1
        pos += size
    assert pos == b-ENTRY


def check(lines, removed=frozenset()):
    if not __debug__:
        raise RuntimeError("enable assertions")
    expected = sorted(cuts(ENTRY, FINAL, probe(0).left-1), key=lambda row: row[1])
    assert len(expected) == 21
    assert removed <= {(a, b) for tag, a, b in expected if tag == "interior"}
    kept = [r for r in expected if r[1:] not in removed]
    stats = Counter()
    for (kind, a, b), line in zip(kept, lines, strict=True):
        x, y, tag, body = line.split(" ", 3)
        assert (int(x), int(y), tag) == (a, b, "final-"+kind)
        verify(a, b, kind, body, stats)
        stats["positions"] += b-a
    assert stats["padding"] == 12
    return len(kept), stats


if __name__ == "__main__":
    from argparse import ArgumentParser
    from pathlib import Path
    parser = ArgumentParser()
    parser.add_argument("stream", type=Path)
    parser.add_argument("--end", type=int, choices=range(5), required=True)
    args = parser.parse_args()
    removed = {(probe(k).left, probe(k).right) for k in range(args.end)}
    with args.stream.open("rt", encoding="ascii") as f:
        print(check((line for line in f if line.split(" ", 3)[2].startswith("final-")), removed))
