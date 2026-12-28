"""Reissue the last row of each wide arithmetic pass of the empty-input run.

Start from the indexed operands and a calculated accumulator. Keep two
constant bands per scan pair in compressed form. Every other instruction
from the last factor bit through the failed dispatch runs separately.
"""
from bisect import bisect_left
from collections import deque
from functools import lru_cache

from check_affine import START, W, column, packed
from check_paired_columns import stamp
from check_paired_events import SELECTED
from check_paired_index import paired_index


def significant(a):
    return (~a if a < 0 else a).bit_length()


def row_start(c):
    w, x, y = c.w, c.x, c.y
    assert significant(x) < w
    if c.div:
        assert x == y > 0
        d = x >> 1
        acc, q = packed(d, w), packed(0, w-1)
    else:
        # The unsigned prefix of a negative factor adds 2^(w-1)
        # to x >> 1. Only an odd y then changes the top bit of d.
        d = (x >> 1)*y
        lower = packed(d, w-1)
        top = int(d < 0)
        if x < 0 and y & 1:
            top ^= 1
        b, n, _ = lower[-1]
        if b == top:
            acc = lower[:-1] + ((b, n+1, 0),)
        else:
            acc = lower + ((top, 1, 0),)
        q = ()
    low = max(significant(y), significant(d))+4
    assert low+4 < w
    return low, d, (packed(x & 1, 1), packed(y, w), acc, (), (), q)


def last_row(start, c):
    """Return the receipt, literal count and number of grouped instructions."""
    low, d, initial = row_start(c)
    stacks = [deque(tape) for tape in initial]
    w = c.w
    base = (w-1)*c.stride
    offset, pc = base, START
    flat = w-low-4
    output = 0 if c.div else c.x*c.y
    assert significant(output) <= low
    hits = []

    def issue(copies=1):
        nonlocal pc, offset
        nxt, reads, writes = column(c.div, pc, stacks)
        if copies > 1:
            # The same PC returns, the two source runs cover the band,
            # and neither destination is read during the repetition.
            assert nxt == pc and len(set(reads) | {k for k, _ in writes}) == 4
        z = 1
        for k in reads:
            tape = stacks[k]
            z *= 5
            if tape:
                b, n, _ = tape.popleft()
                assert n >= copies
                z += 1+b
                if n > copies:
                    tape.appendleft((b, n-copies, 0))
            else:
                assert copies == 1
        for k, b in writes:
            tape = stacks[k]
            n = copies
            if tape and tape[0][0] == b:
                n += tape.popleft()[1]
            tape.appendleft((b, n, 0))
            z = 5*z+3+b
        assert z == c.word(offset)
        if z in SELECTED:
            assert copies == 1
            hits.append((offset, z))
        pc, offset = nxt, offset+copies
        return z

    def band(scan):
        # In either direction this interval is exactly low .. w-5.
        # Each indexed bit here is the corresponding sign extension.
        # The product correction at w-1 lies outside this interval.
        rewind = scan % 2 == 1
        assert divmod(offset-base-1, w+1) == (scan, 4 if rewind else low)
        new = d if c.div and scan < 2 else output
        ybit, oldbit, newbit = int(c.y < 0), int(d < 0), int(new < 0)
        expected = stamp(1+ybit, 1+(newbit if rewind else oldbit), 3+ybit, 3+newbit)
        z = issue(flat)
        assert z == expected == c.word(offset-1)
        return z

    def literal(n):
        return ",".join(str(issue()) for _ in range(n))

    fields = ["PairedLast", start, start+base, low, issue()]
    pairs = 2 if c.div else 1
    for i in range(pairs):
        fields.extend((literal(low), band(2*i), literal(9), band(2*i+1), literal(low+1)))
    assert pc == START
    fields.append(issue())
    assert pc is None and fields[-1] == 5 and offset == c.steps
    assert hits == ([(base+w+1, 29)] if c.div else [])
    expected = ((), packed(c.y, w), packed(output, w), (), (), packed(1, w) if c.div else ())
    assert tuple(map(tuple, stacks)) == expected
    count = 2+pairs*(2*low+10)
    assert count + 2*pairs*flat == offset-base
    return " ".join(map(str, fields))+".", count, 2*pairs*flat


@lru_cache(maxsize=2)
def rows(full):
    if not __debug__:
        raise RuntimeError("enable assertions")
    result = []
    divisions = 0
    for start, c in paired_index(full).column_passes():
        assert c.w == W
        result.append(last_row(start, c))
        divisions += c.div
    assert len(result) == (4999 if full else 251)
    assert divisions == (50 if full else 49)
    return tuple(result)


def predictions(full):
    for line, _, _ in rows(full):
        yield line


def coverage(full):
    """Return literal, previously observed, new and grouped position counts."""
    from check_paired_events import observation
    from check_paired_scans import observations

    events, _, _, ranges = observation(full)
    scan_end = {}
    for _, _, _, end, start, _, _, _ in observations(full):
        scan_end[start] = max(scan_end.get(start, 0), end+8)
    total = overlap = grouped = stop = 0
    for (start, c), (_, n, m) in zip(paired_index(full).column_passes(), rows(full), strict=True):
        pos = start+(W-1)*c.stride
        assert stop <= start and scan_end.pop(start) < pos
        stop = start+c.steps
        assert all(a+size <= pos or stop <= a for a, size in ranges)
        hits = events[bisect_left(events, (pos,)):bisect_left(events, (stop,))]
        assert hits == (((pos+W+1, 29),) if c.div else ())
        overlap += len(hits)
        total += n
        grouped += m
    assert not scan_end
    return total, overlap, total-overlap, grouped


def dense_check():
    """Expand only small receipts against full independent dense passes."""
    from check_affine import expand, run
    from check_column_index import Columns

    cases = steps = 0
    for w in (17, 24):
        products = [(False, x, y) for x in range(-5, 6) for y in range(-5, 6)]
        for div, x, y in products + [(True, x, x) for x in range(1, 6)]:
            c = Columns(div, w, x, y)
            line, literal, grouped = last_row(123, c)
            label, start, pos, low, dispatch, *fields = line.removesuffix(".").split()
            assert label == "PairedLast" and int(start) == 123
            assert int(pos) == 123+(w-1)*c.stride
            assert len(fields) == (11 if div else 6)
            words = [int(dispatch)]
            for j, token in enumerate(fields):
                if j % 5 in (1, 3):
                    words.extend([int(token)]*(w-int(low)-4))
                else:
                    words.extend(map(int, token.split(",")))
            _, tiles = run(div, w, x, y, dense=True)
            assert len(words) == literal+grouped == c.stride+1
            assert words == expand(tiles)[-len(words):]
            cases += 1
            steps += len(words)
    return cases, steps


if __name__ == "__main__":
    print("Dense cases and steps", dense_check(), flush=True)
    for full in (False, True):
        print("Halt" if full else "Two terms", len(rows(full)), coverage(full), flush=True)
    assert rows(True)[:251] == rows(False)
