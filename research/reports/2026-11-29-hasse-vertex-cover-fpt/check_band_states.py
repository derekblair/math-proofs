"""Read both configurations of a single instruction from an affine band.

An entry holds a label and six affine tapes for its first column. The
lookup specializes these at one row, applies the preceding columns in
bulk and issues just the requested instruction. Only the comparison
oracle seeks from the beginning of the arithmetic pass.
"""
from bisect import bisect_right

from check_affine import START, W, at, band, column, run, seed
from check_affine_focus import literal, seek, ticks
from check_column_index import Columns
from check_guided import check_row


def index(c):
    """Record each band source while checking the producer's row families."""
    if not __debug__:
        raise RuntimeError("enable assertions")
    expected, tiles = run(c.div, c.w, c.x, c.y)
    pc, s = START, seed(c.x, c.y, c.w)
    cuts, families = [0], []
    for n, bs in tiles:
        assert n > 0 and pc == START
        if n > 1:
            j, first = check_row(c.div, s, [(z, a, 0) for z, a, _ in bs], 0)
            assert j == START
            line = tuple(tuple((b, a, u-a) for (b, a, _), (_, u, _) in
                               zip(src, dst, strict=True))
                         for src, dst in zip(s, first, strict=True))
            assert at(line, 0) == s and at(line, 1) == first
        else:
            line = s
        states = []
        s = line
        for item in bs:
            states.append((pc, s))
            pc, s, actual = band(c.div, pc, s, n-1, False)
            assert actual == item
        assert check_row(c.div, line, bs, n-1) == (pc, s)
        if n > 1:
            assert pc == START and s == at(line, 1, False)
            s = at(line, n)
        families.append((n, bs, states))
        cuts.append(cuts[-1] + ticks(n, bs))
    assert pc is None and s == expected and cuts[-1] == c.steps
    return cuts, families


def advance(div, pc, src, j):
    """Apply j copies of each addressed operation without j iterations."""
    if not j:
        return src
    dest, reads, writes = column(div, pc, src)
    assert dest == pc
    s = list(src)
    for k in reads:
        if s[k]:
            (b, a, _), *tail = s[k]
            # j is strictly inside the band. Another read must remain.
            assert j < a
            s[k] = ((b, a-j, 0), *tail)
    for k, b in writes:
        count = j
        if s[k] and s[k][0][0] == b:
            count += s[k][0][1]
            s[k] = s[k][1:]
        s[k] = ((b, count, 0), *s[k])
    return tuple(s)


def lookup(div, table, pos):
    cuts, families = table
    if not 0 <= pos < cuts[-1]:
        return None
    k = bisect_right(cuts, pos)-1
    pos -= cuts[k]
    n, bs, states = families[k]
    lo, hi = 0, n
    while lo+1 < hi:
        mid = (lo+hi)//2
        if ticks(mid, bs) <= pos:
            lo = mid
        else:
            hi = mid
    j = pos-ticks(lo, bs)
    for (word, a, d), (pc, line) in zip(bs, states, strict=True):
        if j < a+lo*d:
            src = advance(div, pc, at(line, lo), j)
            dest, dst, item = band(div, pc, src, 0, True)
            assert item == (word, 1, 0)
            return pc, src, word, dest, dst
        j -= a+lo*d
    raise AssertionError("row ended before the selected column")


def check_lead(c, pc, src, pos, lookahead, length):
    """Check the first part of an approach individually and join its last
    edge to the directly addressed source of the remaining instructions.
    """
    dest, _, item = band(c.div, pc, src, 0, False)
    word, size, slope = item
    assert dest == pc and slope == 0 and 0 < length < lookahead < size
    table = ([0, size], [(1, [item], [(pc, src)])])
    last = lookup(c.div, table, length-1)
    following = lookup(c.div, table, length)
    assert last[3:] == following[:2]
    old = src
    for j, (z, label, new) in enumerate(literal(c.div, pc, src, length)):
        assert label == pc and z == word == c.word(pos+j)
        if j+1 == length:
            assert (pc, old, z, label, new) == last
        old = new
    assert j+1 == length and (pc, old, 0) == seek(c.div, pc, src, length)
    return pc, old, lookup(c.div, table, lookahead)


def dense_check():
    cases = steps = 0
    for w in (2, 3, 4, 5, 33, 49, 80, 127):
        if w <= 5:
            examples = ((div, x, y) for div in (False, True) for x in range(1 << w)
                        for y in (range(1, 1 << (w-1)) if div else range(1 << w)))
        else:
            examples = [(False, -1, 1), (False, -3, -5), (False, 49, -48),
                        (True, 0, 1), (True, 1, 1), (True, (1 << w)-1, (1 << (w-1))-1)]
        for div, x, y in examples:
            c = Columns(div, w, x, y)
            table = index(c)
            pc, s = START, seed(x, y, w)
            for pos, (word, dest, dst) in enumerate(literal(div, pc, s, c.steps)):
                assert lookup(div, table, pos) == (pc, s, word, dest, dst)
                pc, s = dest, dst
            assert pc is None and pos+1 == c.steps
            assert lookup(div, table, c.steps) is None
            cases += 1
            steps += c.steps
    return cases, steps


def predictions():
    for div, x, y in ((False, -1, 1), (False, -3, -5), (False, 49, -48), (True, 1, 1)):
        c = Columns(div, W, x, y)
        table = index(c)
        probes = [0, 1, W//2, W, W+1, c.stride-1, c.stride,
                  (W//2)*c.stride + W//2, c.steps-2, c.steps-1, c.steps]
        for pos in probes:
            hit = lookup(div, table, pos)
            pc, s, spare = seek(div, START, seed(x, y, W), pos)
            assert not spare
            if pos == c.steps:
                assert pc is None and hit is None
            else:
                word, dest, dst = next(literal(div, pc, s, 1))
                assert hit == (pc, s, word, dest, dst) and word == c.word(pos)
        yield f"BandStates {'div' if div else 'mul'} {x} {y} steps {c.steps} probes {len(probes)}."


if __name__ == "__main__":
    print("cases and complete instruction pairs", dense_check())
    print(*predictions(), sep="\n")
