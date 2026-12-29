"""Independent cuts and six tape states for all four unit-division scans.

Compare both ends with the seek-based generator. The same cuts feed
the Lean execution check. Predicted states are never native receipts.
"""
from check_affine import W
from check_div_gaps import later, schedule, slices
from check_div_receipts import coordinates, validate


def address(p):
    """Use the dispatch polynomial and the next scan boundary, not a seek."""
    assert 0 <= p < 196
    k = p//4
    _, first, end, start, row, phase = coordinates(k)
    a = first + (p % 4)*W*W
    i, offset = divmod(a-start, 4*W+5)
    scan, col = divmod(offset-1, W+1)
    b = start+i*(4*W+5)+(scan+1)*(W+1)-4096
    assert 0 < i < W-2 and 0 <= scan < 4 and 0 < col < W-4096
    if p % 4 == 0:
        assert (b, i, scan) == (end, row, phase)
    return a, b, start, i, scan


def shape(row, scan, col, w=W):
    """Tape order is factor, operand, accumulator, saved, result, quotient.

    The unconsumed factor and reversed divisor each end in a single one.
    The quotient grows on the failed read of the comparison, once per row.
    """
    assert 0 <= row < w-2 and 0 <= scan < 4 and 0 < col < w
    factor = w-row-1
    h = col if scan % 2 else w-col
    t = w-h
    q = row+int(scan != 0)
    return (factor, factor-1, h, h, h, h, t, t-1, t, t, q, q)


def cuts(p, parts):
    assert parts > 0
    a, b, start, i, scan = address(p)
    base = start+i*(4*W+5)+1+scan*(W+1)
    for j in range(parts+1):
        pos = a+(b-a)*j//parts
        yield pos, shape(i, scan, pos-base)


def predictions():
    for p in range(196):
        parts = 56 if p % 4 else 32
        for j, (at, state) in enumerate(cuts(p, parts)):
            yield f"PairedProbeCut {p} {j} {at} {','.join(map(str, state))}."


def compare(plan, first, parts):
    """Reconstruct the request and expected return from absolute clocks only."""
    for k, a, b, start, c, i, scan in plan:
        p = 4*k if first else k
        assert (a, b, start, i, scan) == address(p)
        assert (c.div, c.w, c.x, c.y) == (True, W, 1, 1)
        src = 3 if scan % 2 else 1
        dst = 4-src
        points = iter(cuts(p, parts))
        left, before = next(points)
        items = slices([(k, a, b, start, c, i, scan)], parts)
        for j, ((key, data, want), (right, after)) in enumerate(zip(items, points, strict=True)):
            n = right-left
            assert n > 0 and key == (k, j, left, right)
            assert tuple(map(int, data.split())) == (
                n, scan, src, src+1, dst, dst+1, 793, *before, -1, -1)
            assert want == (n, scan, 793, *after)
            left, before = right, after
        assert left == b


def plans(full):
    if not __debug__:
        raise RuntimeError("enable assertions")
    old, new = list(schedule(full)), list(later(full))
    assert [r[0] for r in old] == list(range(49))
    assert [r[0] for r in new] == [p for p in range(196) if p % 4]
    compare(old, True, 32)
    compare(new, False, 56)
    return old, new


def receipts(full, first_lines, later_lines, end):
    """Only the explicit prefix of validated later logs is eligible for credit."""
    assert 0 < end <= 147
    old, new = plans(full)
    prior, _ = validate(old, first_lines, 32)
    spans, lanes = validate(new[:end], later_lines, 56)
    return prior, spans, lanes


def batches(full):
    """Independent unit cuts for the six grouped selections in the driver."""
    from check_sample_order import expected

    gaps = [(a, b) for a, b, *_ in expected()]
    later_gaps = [(a, b) for a, b, tag, *_ in expected() if tag == "sample-interior"]
    assert later_gaps == [address(p)[:2] for p in range(196) if p % 4]
    for terms in ([2, 49] if full else [2]):
        for n in (0, 1, 2, 3, 4, 147):
            selected = set(later_gaps[:n])
            kept = [(a, b) for a, b in gaps if (a, b) not in selected]
            assert len(kept) == 980-n
            size = sum(b-a for a, b in selected)
            left = sum(b-a for a, b in kept)
            yield f"PairedProbeBatch {terms} {n} {size} {len(kept)} {left}."


def restarts(full):
    """Consume the sample gaps in time order, using their exact cropped bands."""
    from check_sample_order import coalesce, expected

    rows = list(expected())
    assert len(rows) == 980
    pending = [(a, b, parts) for a, b, tag, _, parts in rows if tag == "sample-interior"]
    assert len(pending) == 147
    for terms in ([2, 49] if full else [2]):
        left = sum(b-a for a, b, *_ in rows)
        extra = 0
        for j, (a, b, pieces) in enumerate(pending):
            p = 4*(j//3)+1+j%3
            assert (a, b) == address(p)[:2] and coalesce(pieces) == [(1, [(793, b-a)])]
            left -= b-a
            if j >= 4:
                extra += b-a
                yield f"PairedProbeResume {terms} {j} {p} {b-a} {extra} {979-j} {left}."
        assert extra == 225459276351745486
        assert left == sum(b-a for a, b, tag, *_ in rows if tag != "sample-interior")
