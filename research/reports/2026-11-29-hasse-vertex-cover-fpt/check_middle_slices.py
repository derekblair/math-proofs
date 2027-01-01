"""Recheck the ordered intersection of every gap with a middle cycle.

Check the two end fragments from the operand digits. Recheck each
whole family from its own entry tapes after shifting its base row.
This is grouped replay, with no credit for individual observations.
"""
from collections import Counter
from hashlib import sha256

from check_affine import W, counts
from check_column_runs import slice_runs
from check_div_receipts import coordinates
from check_gap_partition import cuts
from check_middle_cycles import MARGIN, indexed, records, validate
from check_middle_gaps import prefix
from check_paired_index import paired_index
from check_scan_interiors import append
from check_tile_slices import crop, encode, runs


def verify_parts(c, start, end, parts):
    """The two clocks are relative to the beginning of the pass."""
    pos = start
    for n, bs in parts:
        i, col = divmod(pos, c.stride)
        if n > 1:
            assert col == 0
            validate(c, i, n, bs)
            pos += c.stride*n
        else:
            actual, expected = [], []
            for z, a, _ in bs:
                append(actual, z, a)
                pos += a
            stop = pos-i*c.stride
            assert col < stop <= c.stride
            left = 0
            for z, length in indexed(c, i):
                right = left+length
                size = min(stop, right)-max(col, left)
                if size > 0:
                    append(expected, z, size)
                left = right
            assert left == c.stride and expected == actual
    assert pos == end and runs(parts) == slice_runs(c, start, end)


def survey(full, end):
    if not __debug__:
        raise RuntimeError("enable assertions")
    assert 0 <= end <= 49
    removed = {coordinates(k)[1:3] for k in range(end)}
    gaps, steps = Counter(), Counter()
    families = varying = stored = 0
    pos = W*W//3+W//5
    digest = sha256()
    passes = paired_index(full).column_passes()
    for (start, c), (key, lo, hi, bs) in zip(passes, records(full), strict=True):
        n = W-2*MARGIN
        assert start == key and hi-lo == n*c.stride
        for kind, left, right in cuts(start, c, pos):
            a, b = max(left, lo), min(right, hi)
            if a >= b:
                assert kind == "padding"
                continue
            if (a, b) in removed:
                assert kind == "interior" and (a, b) == (left, right)
                removed.remove((a, b))
                continue
            if (a, b) != (left, right):
                assert kind == "between"
                kind = "clipped"
            parts = crop([(n, bs)], a-lo, b-lo)
            verify_parts(c, a-start, b-start, parts)
            assert counts(parts) == (prefix(bs, c.stride, n, b-lo) -
                                     prefix(bs, c.stride, n, a-lo))
            digest.update(f"{a} {b} {encode(parts)}\n".encode())
            gaps[kind] += 1
            steps[kind] += b-a
            for m, row in parts:
                stored += len(row)
                if m > 1:
                    families += 1
                    varying += any(d for _, _, d in row)
        pos += (4 if c.div else 2)*W*W
    assert not removed and gaps["clipped"] == 2*len(records(full))
    assert gaps["interior"]+end == (10098 if full else 600)
    assert families == gaps["between"]+gaps["clipped"]
    print("Terms", 49 if full else 2, "excluded probes", end, "slices", gaps.total(),
          "positions", steps.total(), "families", families, "varying", varying, "stored bands", stored)
    for kind in sorted(gaps):
        print(kind, gaps[kind], steps[kind])
    print("Middle slice SHA-256", digest.hexdigest(), flush=True)


if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser()
    parser.add_argument("--end", type=int, default=0)
    args = parser.parse_args()
    for full in (False, True):
        survey(full, args.end)
    assert records(True)[:len(records(False))] == records(False)
