"""Count action runs on any slice of one signed product or unsigned division.

At row boundaries the next dispatch (6 or 7) differs from the failed
rewind (5). Inside scans count bit changes. At the very end the failed
dispatch (5) merges with the preceding failed rewind.
"""
from check_scan_interiors import arithmetic
from check_word_runs import Runs, changes, split_changes


def whole(c, lo, hi):
    """Summarize complete rows [lo,hi), with no final failed dispatch."""
    w, x, y = c.w, c.x, c.y
    assert 0 <= lo <= hi <= w
    if lo == hi:
        return Runs()
    start = lo
    count = (9 if c.div else 5)*(hi-lo)
    if x < 0:
        assert not c.div
        # After i leading ones, the prefix product is (2**i-1)*y.
        # Once the high and low patterns separate, only the lengths
        # of the two sign extensions vary until a high bit is lost.
        pad = y.bit_length()+2
        while lo < min(hi, pad):
            old = ((1 << lo)+(x >> (w-lo)))*y
            new = ((2 << lo)+(x >> (w-lo-1)))*y
            count += changes(w, y, old, new)
            lo += 1
        end = min(hi, w-max(pad, (~x).bit_length()))
        if lo < end:
            each = split_changes(w, lo, y, -y, -y)
            assert each == split_changes(w, end-1, y, -y, -y)
            count += (end-lo)*each
            lo = end
    else:
        end = min(hi, w-x.bit_length())
        if lo < end:
            count += (end-lo)*(1+c.div)*changes(w, y, 0, 0)
            lo = end
    for i in range(lo, hi):
        p = x >> (w-i-1)
        if c.div:
            old = (p >> 1) % y
            count += changes(w, y, old, old) + changes(w, y, old, p % y)
        elif x < 0:
            count += split_changes(w, i, y, (p >> 1)*y, p*y)
        else:
            count += changes(w, y, (p >> 1)*y, p*y)
    return Runs((hi-start)*c.stride, count, c.word(start*c.stride), 5)


def partial(c, i, lo, hi):
    """Cut the first or last row, including any failed reads in the slice."""
    assert 0 <= i < c.w and 0 <= lo < hi <= c.stride
    runs = Runs()
    if not lo:
        z = c.word(i*c.stride)
        runs = Runs(1, 1, z, z)
    for scan in range(4 if c.div else 2):
        base = 1+scan*(c.w+1)
        a, b = max(0, lo-base), min(c.w, hi-base)
        if a < b:
            pieces = arithmetic(c, i, scan, a, b)
            runs += Runs(b-a, len(pieces), pieces[0][0], pieces[-1][0])
        if lo <= base+c.w < hi:
            z = c.word(i*c.stride+base+c.w)
            runs += Runs(1, 1, z, z)
    assert runs.steps == hi-lo
    return runs


def slice_runs(c, a, b):
    """Use at most two partial rows, even if both cuts are in one scan."""
    assert 0 <= a <= b <= c.steps
    result = Runs()
    stop = min(b, c.steps-1)
    i, offset = divmod(a, c.stride)
    j, rest = divmod(stop, c.stride)
    if a < stop:
        if offset:
            result += partial(c, i, offset, min(c.stride, stop-i*c.stride))
            i += 1
        if i <= j:
            result += whole(c, i, j)
            if rest:
                result += partial(c, j, 0, rest)
    if a < b == c.steps:
        result += Runs(1, 1, 5, 5)
    assert result.steps == b-a
    return result


def dense_check():
    """Compare with literal steps, including cuts on both sides of failed reads."""
    from check_affine import expand, run
    from check_column_index import Columns
    from check_word_runs import literal

    cases = steps = 0
    for w in (1, 3, 6, 17, 28):
        n = min(4, 1 << (w-1))
        for div in (False, True):
            for x in (range(2*n) if div else range(-n, n)):
                for y in (range(1, 2*n) if div else range(-n, n)):
                    c = Columns(div, w, x, y)
                    words = expand(run(div, w, x, y, dense=True)[1])
                    assert c.steps == len(words)
                    cuts = {0, 1, w, w+1, w+2, c.stride, c.steps-2, c.steps-1, c.steps}
                    for a in sorted(cuts):
                        for b in sorted(cuts):
                            if a <= b:
                                assert slice_runs(c, a, b) == literal(words[a:b]), (c, a, b)
                                cases += 1
                                steps += b-a
    return cases, steps


if __name__ == "__main__":
    print("Dense column slices and positions", dense_check())
