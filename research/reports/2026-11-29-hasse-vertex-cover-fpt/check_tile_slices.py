"""Lossless slices of positive affine rows of constant total length.

The Lean reader bisects by area, including for unequal row lengths.
Here use division by the stride and intersect each band horizontally.
No individual observations are added by cutting a grouped stream.
"""
from check_affine import counts, expand
from check_word_runs import Runs, literal


def row_part(bs, i, lo, hi):
    """Keep every intersected band, even next to an equal word."""
    part, start = [], 0
    for z, a, d in bs:
        end = start+a+i*d
        length = min(end, hi)-max(start, lo)
        if length > 0:
            part.append((z, length, 0))
        start = end
    assert 0 <= lo < hi <= start and sum(a for _, a, _ in part) == hi-lo
    return 1, tuple(part)


def crop(tiles, lo, hi):
    """Return only nonempty tiles. Detach the row containing the first word."""
    assert 0 <= lo <= hi
    pieces, start = [], 0
    for n, bs in tiles:
        assert n > 0 and bs and all(min(a, a+(n-1)*d) > 0 for _, a, d in bs)
        assert not sum(d for _, _, d in bs)
        stride = sum(a for _, a, _ in bs)
        end = start+n*stride
        left, right = max(start, lo), min(end, hi)
        if left < right:
            first, x = divmod(left-start, stride)
            stop, y = divmod(right-start, stride)
            if left == lo:
                pieces.append(row_part(bs, first, x, y if first == stop else stride))
                first += 1
            if first < stop:
                pieces.append((stop-first, tuple((z, a+first*d, d) for z, a, d in bs)))
            if first <= stop and y:
                pieces.append(row_part(bs, stop, 0, y))
        start = end
    assert hi <= start and counts(pieces).total() == hi-lo
    return tuple(pieces)


def runs(tiles):
    result = Runs()
    for n, bs in tiles:
        row = literal([z for z, _, _ in bs])
        stride = sum(a for _, a, _ in bs)
        result += Runs(stride, row.count, row.first, row.last).repeat(n)
    return result


def encode(tiles):
    def tile(n, bs):
        return str(n)+":"+",".join(f"{z}*{a}/{d}" for z, a, d in bs)
    return " ".join(tile(n, bs) for n, bs in tiles)


def dense_check():
    """All cuts, including both empty ends and cuts on a repeated word."""
    from check_unit_packets import packets
    cases = steps = 0
    for tiles in (packets(4), packets(6),
                  [(4, [(6, 1, 0), (7, 4, -1), (7, 1, 1), (6, 1, 0)]),
                   (3, [(6, 2, 1), (5, 3, -1)])]):
        words = expand(tiles)
        for lo in range(len(words)+1):
            for hi in range(lo, len(words)+1):
                parts = crop(tiles, lo, hi)
                assert expand(parts) == words[lo:hi]
                assert runs(parts) == literal(words[lo:hi])
                cases += 1
                steps += hi-lo
    return cases, steps


if __name__ == "__main__":
    print("Dense tile slices and positions", dense_check())
