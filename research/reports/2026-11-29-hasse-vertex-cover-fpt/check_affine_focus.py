"""Stop inside an arithmetic scan, issue a literal window, then resume.

Offsets count original instructions from Mul.next or Div.dispatch.
The failed factor test is the last instruction of each isolated loop.
"""
from check_affine import START, W, at, band, column, repeat, row, run, seed, wide


def ticks(n, bands):
    return sum(n*a + n*(n-1)//2*d for _, a, d in bands)


def rows_before(div, s, budget):
    """Recheck a shorter family when the original end lies past the cut."""
    t, _ = row(div, s)
    tile = repeat(div, s, t)
    if tile is None:
        return None
    end, bands, n = tile
    size = ticks(n, bands)
    if size <= budget:
        return end, size
    line = tuple(tuple((b, a, u-a) for (b, a, _), (_, u, _) in zip(src, dst, strict=True))
                 for src, dst in zip(s, t, strict=True))
    assert at(line, 0) == s and at(line, 1) == t
    # As in stride, use the mean length only for a proposal.
    cap = budget // (size // n)
    if cap < 3:
        return None
    for n in (cap, cap//2):
        hit = row(div, line, n-1)
        if hit and hit[0] == at(line, 1, False):
            size = ticks(n, hit[1])
            if size <= budget:
                return at(line, n), size
    return None


def seek(div, pc, s, budget):
    """Return the live label, every tape and any unused instructions."""
    while budget and pc is not None:
        if pc == START and s[0] and s[0][0][1] > 32:
            tile = rows_before(div, s, budget)
            if tile is not None:
                s, used = tile
                assert 0 < used <= budget
                budget -= used
                continue
        j, t, (_, n, _) = band(div, pc, s, 0, False)
        if n > budget:
            # Force a boundary in the first input run. Reissue the band
            # so every other read and write follows the shorter scan.
            assert j == pc
            k = column(div, pc, s)[1][0]
            b, a, d = s[k][0]
            assert d == 0 and a >= n
            tape = ((b, budget, 0), (b, a-budget, 0)) + s[k][1:]
            split = s[:k] + (tape,) + s[k+1:]
            j, t, (_, n, _) = band(div, pc, split, 0, False)
            assert j == pc and n == budget
        pc, s, budget = j, t, budget-n
    return pc, s, budget


def literal(div, pc, s, length):
    """One instruction at a time, retaining the state after each readout."""
    for _ in range(length):
        if pc is None:
            break
        pc, s, (z, n, _) = band(div, pc, s, 0, True)
        assert n == 1
        yield z, pc, s


def dense_check():
    windows = issued = 0
    for w in (2, 3, 8, 33, 34, 49, 80, 127):
        for div, x, y in ((False, -1, 1), (False, -3, -5), (False, 49, -48), (True, 1, 1)):
            start = seed(x, y, w)
            stride = 4*w+5 if div else 2*w+3
            end = w*stride+1
            mid = (w//2)*stride
            stops = {0, 1, w, end-1, end, end+1}
            for boundary in (mid, mid+w+1, mid+stride, end-1):
                stops.update(max(0, boundary+i) for i in (-7, -1, 0, 1))
            # One uninterrupted literal pass supplies the oracle, keeping
            # just the states and words needed at the requested positions.
            keep = {pos+i for pos in stops for i in range(20)}
            dense = {0: (None, START, start)}
            for i, step in enumerate(literal(div, START, start, end+1), 1):
                if i in keep:
                    dense[i] = step
            assert i == end and dense[end][1] is None
            for pos in sorted(stops):
                _, pc, s = dense[min(pos, end)]
                j, t, spare = seek(div, START, start, pos)
                assert (j, t, spare) == (pc, s, max(0, pos-end))
                steps = list(literal(div, j, t, 19))
                assert steps == [dense[k] for k in range(pos+1, min(end, pos+19)+1)]
                windows += 1
                issued += len(steps)
    return windows, issued


def word_at(tiles, index):
    """Independent lookup in the uncut run. Expand just one row position."""
    for n, bands in tiles:
        size = ticks(n, bands)
        if index >= size:
            index -= size
            continue
        lo, hi = 0, n
        while lo+1 < hi:
            mid = (lo+hi)//2
            if ticks(mid, bands) <= index:
                lo = mid
            else:
                hi = mid
        index -= ticks(lo, bands)
        for z, a, d in bands:
            if index < a+lo*d:
                return z
            index -= a+lo*d
        raise AssertionError("row ended early")
    raise AssertionError("past the last factor test")


def predictions():
    for div, x, y, hist in wide():
        stride = 4*W+5 if div else 2*W+3
        offset = (W//2)*stride + W-7
        pc, s, spare = seek(div, START, seed(x, y, W), offset)
        assert spare == 0
        steps = list(literal(div, pc, s, 19))
        expected, tiles = run(div, W, x, y)
        words = [z for z, _, _ in steps]
        assert words == [word_at(tiles, offset+i) for i in range(19)]
        _, j, t = steps[-1]
        assert seek(div, j, t, sum(hist.values())-offset-19+1) == (None, expected, 1)
        name = "div" if div else "mul"
        yield f"AffineFocus {name} {x} {y} at {offset} words {','.join(map(str, words))}."


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print("small windows and literal instructions", dense_check())
    print(*predictions(), sep="\n")
