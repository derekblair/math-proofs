"""Issue individual arithmetic instructions from a reconstructed row.

Use this for probes in the sign extension of the first operand. The
operands come from the paired run. The checkpoint at the start of a
row is calculated, then the instruction interpreter runs on those tapes.
"""
from check_affine import START, band, packed
from check_affine_focus import literal, seek


def after_ones(y, w, i):
    """The accumulator after i leading ones is (2**i - 1)*y modulo 2**w.

    Pack its low i bits and the signed high part separately. The low
    part borrows one precisely when y is positive.
    """
    assert 0 <= i < w
    if i <= y.bit_length():
        # Here even the shifted value uses at most twice the input bits.
        return packed((y << i)-y, w)
    lo = packed(-y, i)
    hi = packed(y-int(y > 0), w-i)
    if lo[-1][0] != hi[0][0]:
        return lo + hi
    b, n, _ = lo[-1]
    return lo[:-1] + ((b, n+hi[0][1], 0),) + hi[1:]


def row_start(c, i):
    """Reconstruct all six tapes just before the next factor test."""
    w, x, y = c.w, c.x, c.y
    assert 0 <= i < w
    prefix = x >> (w-i)
    if c.div:
        assert prefix == 0 and x >= 0 and y > 0
    else:
        assert prefix in (0, -1)
    acc = packed(0, w) if prefix == 0 else after_ones(y, w, i)
    quo = packed(0, i) if c.div else ()
    return packed(x, w-i)[::-1], packed(y, w), acc, (), (), quo


def check_address(w, end, forward, left, q, words):
    """Infer the operation, row and scan using only live heights and words."""
    assert 0 < left < w-1
    i = w-left-1
    div = q != 0
    dispatch = words[9] in (6, 7)
    if forward:
        scan = 2 if div and q != i else 0
    else:
        scan = 3 if div and dispatch else 1
    assert not div or q == (i if scan == 0 else i+1)
    assert dispatch == (scan == (3 if div else 1))
    assert words[8] == (28 if div and scan == 0 else 5)
    # The caller counts end from its own first dispatch.
    assert i*(4*w+5 if div else 2*w+3)+(scan+1)*(w+1) == end


def replay(c, pos, lookahead=0, *, interior=False, approach=0, lead=0, radius=8):
    """Issue the probe and a window centered on its failed read.

    pos is relative to the first factor dispatch. Require at least
    radius columns before the end of the scan and radius instructions
    after its failed read within this arithmetic pass. Compare all six
    final tapes with a separate grouped continuation from the probe.
    """
    if not __debug__:
        raise RuntimeError("enable assertions")
    i, offset = divmod(pos, c.stride)
    assert offset > 0
    col = (offset-1) % (c.w+1)
    gap = c.w-col
    assert 8 <= radius <= gap and pos+gap+radius < c.steps
    # Issue dispatch separately so seek never speculates across rows.
    pc, tapes, _ = band(c.div, START, row_start(c, i), 0, dense=True)
    assert 0 <= lead and 0 <= approach <= lookahead-lead and lookahead <= col
    pc, tapes, spare = seek(c.div, pc, tapes, offset-1-lookahead)
    assert not spare
    if lookahead:
        # The Lean probe asks the uncut band for this same position.
        _, _, (predicted, count, _) = band(c.div, pc, tapes, 0, dense=False)
        assert lookahead < count
        grouped = seek(c.div, pc, tapes, lookahead)
        if lead:
            from check_band_states import check_lead
            pc, tapes, indexed = check_lead(c, pc, tapes, pos-lookahead, lookahead, lead)
        pc, tapes, spare = seek(c.div, pc, tapes, lookahead-lead-approach)
        assert not spare
        # Start from this live position. Each single instruction must
        # agree with the proposed word and with its own indexed column.
        for j in range(pos-approach, pos):
            pc, tapes, (z, n, _) = band(c.div, pc, tapes, 0, dense=True)
            assert n == 1 and z == predicted == c.word(j)
        assert grouped == (pc, tapes, 0)
    src = 3 if pc[0] == "restore" else 1
    assert sum(n for _, n, _ in tapes[src]) == gap
    left, q = (sum(n for _, n, _ in tapes[k]) for k in (0, 5))
    if lead:
        assert indexed[:2] == (pc, tapes)
    pc, tapes, (probe, n, _) = band(c.div, pc, tapes, 0, dense=True)
    if lead:
        assert indexed[2:] == (probe, pc, tapes)
    assert n == 1 and (not lookahead or probe == predicted)
    grouped = seek(c.div, pc, tapes, gap+radius)
    words = []
    if gap == radius:
        words.append(probe)
    else:
        pc, tapes, spare = seek(c.div, pc, tapes, gap-radius-1)
        assert not spare
    start = pos+gap-radius
    for z, pc, tapes in literal(c.div, pc, tapes, 2*radius+1-len(words)):
        assert z == c.word(start+len(words))
        words.append(z)
    assert len(words) == 2*radius+1 and words[radius] in (5, 28, 29)
    assert (pc, tapes, 0) == grouped
    if interior:
        check_address(c.w, pos+gap, src == 1, left, q, words[radius-8:radius+9])
    return probe, words
