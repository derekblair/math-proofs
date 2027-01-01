"""Check the order of addressed transfers, including the gaps between them.

A tile of a single tag can end inside a scan. A repeated mixed row must
match a complete template after summing adjacent affine lengths. Never
expand a wide column or loop. Independent paired predictions come from
the dispatch clocks and register wiring in the Python instruction index.
"""
from collections import deque
from itertools import groupby

from check_address_tags import LAGRANGE, SAMPLE, recode
from check_affine import W, expand
from check_affine_focus import ticks
from check_column_index import Columns
from check_paired_index import paired_index


def line(w, tag, div):
    return [(1, 0)] + [(w, tag), (1, 0), (w, tag+1), (1, 0)] * (1+div)


def script(c):
    return [(c.w, line(c.w, 1, c.div)), (1, [(1, 0)])]


def matches(plan, tiles):
    pending = deque(plan)
    for n, bands in tiles:
        if not pending or not bands or n < 1:
            return False
        k, r = pending.popleft()
        if k < 1 or not r:
            return False
        z = bands[0][0]
        if all(b[0] == z for b in bands):
            length = ticks(n, bands)
            m, y = r[0]
            if y != z or length > m:
                return False
            if k > 1:
                pending.appendleft((k-1, r))
            suffix = ([(m-length, y)] if m > length else []) + r[1:]
            if suffix:
                pending.appendleft((1, suffix))
            continue
        merged = []
        for tag, group in groupby(bands, lambda b: b[0]):
            a = d = 0
            for _, v, delta in group:
                if min(v, v+(n-1)*delta) <= 0:
                    return False
                a += v
                d += delta
            if d:
                return False
            merged.append((a, tag))
        if merged != r or n > k:
            return False
        if n < k:
            pending.appendleft((k-n, r))
    return not pending


def check(c):
    plan, tiles = script(c), recode(c)
    assert matches(plan, tiles)
    # Single-row output can arrive as one tile per individual band.
    split = [(k, bs) for n, bands in tiles for k, bs in
             ([(1, [b]) for b in bands] if n == 1 else [(n, bands)])]
    assert matches(plan, split)
    assert not matches(plan, split[:-1]) and not matches(plan, split + split[-1:])
    assert not matches([(c.w, line(c.w, 3, c.div)), plan[1]], tiles)
    if c.w < 128:
        tags = [tag for k, r in plan for _ in range(k) for n, tag in r for _ in range(n)]
        assert tags == expand(tiles)
        assert matches(plan, [(1, [(z, 1, 0)]) for z in tags])
    return c.steps


def dense_check():
    cases = steps = 0
    for w in (2, 3, 4, 34, 80, 127):
        if w < 5:
            examples = ((div, x, y) for div in (False, True) for x in range(1 << w)
                        for y in (range(1, 1 << (w-1)) if div else range(1 << w)))
        else:
            examples = [(False, -1, 1), (False, -3, -5), (False, 49, -48), (True, 1, 1)]
        for div, x, y in examples:
            steps += check(Columns(div, w, x, y))
            cases += 1
    return cases, steps


def predictions(full):
    if not __debug__:
        raise RuntimeError("enable assertions")
    for div, x, y in ((False, -1, 1), (False, -3, -5), (False, 49, -48), (True, 1, 1)):
        c = Columns(div, W, x, y)
        yield f"ColumnOrder {'div' if div else 'mul'} {x} {y} steps {check(c)}."
    if full:
        trace = paired_index(True)
        base = 0
        for start, c in trace.column_passes():
            tag = {SAMPLE: 1, LAGRANGE: 3}[trace.column_keys[start]]
            assert c.w == W and base < start
            gap = start-base
            base = start+c.steps-1
            assert base == start+W*sum(n for n, _ in line(W, tag, c.div))
            yield f"PairedOrder {start} gap {gap} tag {tag} scans {4 if c.div else 2} end {base}."
        assert base < trace.steps
        yield f"PairedOrder halt {trace.steps} gap {trace.steps-base}."


if __name__ == "__main__":
    print("Small cases and positions", dense_check())
    print(*predictions(True), sep="\n")
