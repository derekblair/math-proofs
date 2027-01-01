"""Five packets for every unit division in the empty sample sweep.

Derive the action schedule from the two low bits, independently of
the affine loop finder. Check it from the six entry tapes. The long
packet describes many rows and gives no individual observation credit.
"""
from itertools import islice

from check_affine import W, packed
from check_div_receipts import coordinates
from check_guided import guided
from check_paired_index import paired_index


def packets(width):
    assert width >= 4

    def row(last):
        # The comparison writes one quotient bit on its failed read.
        # Both rewinds read the low divisor bit last.
        words = [6+last, 923, 793, 28+last, 793, 923, 5, 923, 793, 5, 793, 923, 5]
        return [(z, width-1 if z == 793 else 1, 0) for z in words]

    return [(1, row(0)), (width-3, row(0)), (1, row(0)), (1, row(1)), (1, [(5, 1, 0)])]


def verify(c):
    """The row reader checks the affine family including its endpoints."""
    w = c.w
    assert c.div and (c.x, c.y) == (1, 1)
    items = packets(w)
    assert guided(True, w, c.x, c.y, items) == (
        ((), packed(1, w), packed(0, w), (), (), packed(1, w)), c.steps)
    pos = 0
    for n, bs in items:
        assert sum(a for _, a, _ in bs) == (c.stride if pos < c.steps-1 else 1)
        for j in {0, n-1}:
            t = pos + j*c.stride
            for z, length, slope in bs:
                assert slope == 0 and c.word(t) == c.word(t+length-1) == z
                t += length
        pos += n*sum(a for _, a, _ in bs)
    assert pos == c.steps and c.word(pos) is None
    return items


def predictions(full):
    if not __debug__:
        raise RuntimeError("enable assertions")
    schedule = list(islice(paired_index(full).column_passes(), 49))
    assert len(schedule) == 49
    for k, (start, c) in enumerate(schedule):
        assert c.w == W and start == coordinates(k)[3]
        items = verify(c)
        rows = ",".join(str(n) for n, _ in items)
        body = " ".join(",".join(f"{z}*{a}" for z, a, _ in bs) for _, bs in items)
        yield f"PairedUnit {start} {start+c.steps} {rows} {body}."


if __name__ == "__main__":
    lines = list(predictions(True))
    assert lines == list(predictions(False))
    print(*lines, sep="\n")
