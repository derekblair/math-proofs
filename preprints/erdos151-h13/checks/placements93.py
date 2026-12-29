"""Four independent marks on the restored graph of the 132-edge case.

Use replay74.cpp for small departures and cuts at 27 vertices. Read the
numbered 25/66 tables from the Lean source.
"""
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut74 import build, canonical_order
from cut75 import FAMILY, inputs
from cut83 import inputs as high_inputs
from floor127 import departures
from replay74 import Replay
from seven_extensions import possible


def placed(graph):
    """Try independent marks in increasing order. Track vertices hit twice."""
    n = len(graph)
    assert 24 <= n <= 27

    def visit(left, rows, covered, twice):
        k = len(rows)
        if k == 4:
            return twice.bit_count() == n-22
        while left.bit_count() >= 4-k:
            bit = left & -left
            left ^= bit
            row = graph[bit.bit_length()-1]
            if row & twice or any((row & r).bit_count() > 1 for r in rows):
                continue
            new = twice | (row & covered)
            if new.bit_count() > n-22:
                continue
            # Each remaining mark removes at most one current private
            # vertex from any one of the selected rows.
            selected = rows + (row,)
            if not all(4 <= (r & ~new).bit_count() <= 7-k for r in selected):
                continue
            if visit(left & ~row, selected, covered | row, new):
                return True
        return False

    return visit((1 << n)-1, (), 0, 0)


def small_inputs(q, c):
    if (q, c) != (18, 32):
        return list(inputs(q, c).values())
    tables = []
    for path in sorted(FAMILY.glob('RamseyLocal66Mask[0-9]*.lean')):
        for raw in re.findall(r'def base\d+ : Graph := \[([\d, ]+)\]', path.read_text()):
            tables.append(tuple(map(int, raw.split(','))))
    assert len(set(tables)) == len(tables) == 382
    return tables


def test(g, n, e):
    assert len(g) == n and sum(x.bit_count() for x in g) == 2*e
    assert not placed(g), (n, e, g)


def order24(engine):
    for e, b in [(56, 94), (57, 96)]:
        floors = dict(enumerate([14, 24, 30, 37, 44, 51, 57, 66], 16))
        keys = departures(24, e, 6, 4, b, floors)
        targets = set()
        total = 0
        for q, c in sorted(keys):
            d = 23-q
            tables = small_inputs(q, c)
            count = 0
            for g in tables:
                assert len(g) == q and sum(x.bit_count() for x in g) == 2*c
                for rows in engine.lists(g, 6, d, e-c-d):
                    count += 1
                    targets.add(canonical_order(build(g, rows))[0])
            print(24, e, q, c, len(tables), count, flush=True)
            total += count
        for g in targets:
            test(g, 24, e)
        print(24, e, 'lists', total, 'tables', len(targets), 'placed', 0, flush=True)
        assert (total, len(targets)) == {56: (1192, 51), 57: (84585, 3419)}[e]


def order25():
    count = 0
    for path in sorted(FAMILY.glob('RamseyLocal66Spoke[0-9]*.lean')):
        for raw in re.findall(r'⟨\[([\d, ]+)\]', path.read_text()):
            test(tuple(map(int, raw.split(','))), 25, 66)
            count += 1
    assert count == 21493
    print(25, 66, 'tables', count, 'placed', 0, flush=True)


def order27(engine):
    # Section 658 already excludes (19,39) at both budgets.
    for q, c in [(19, 37), (19, 38), (20, 44), (20, 45), (21, 51), (21, 52), (22, 60)]:
        d = 26-q
        if q == 22:
            g, = high_inputs(q, c).values()
            assert not possible(g, d, 85-c-d, enlarge=False)
            print(27, 'through 85', q, c, 'no rows within budget', flush=True)
            continue
        tables = (inputs if q <= 20 else high_inputs)(q, c)
        for e in (84, 85):
            count = 0
            for g in tables.values():
                for rows in engine.lists(g, 6, d, e-c-d):
                    count += 1
                    test(build(g, rows), 27, e)
            print(27, e, q, c, len(tables), count, 'placed', 0, flush=True)


def positive():
    for n in range(24, 28):
        g = [0]*n
        for i in range(4):
            for j in range(4+4*i, 8+4*i):
                g[i] |= 1 << j
                g[j] |= 1 << i
        for j, pair in enumerate([(0, 1), (0, 2), (1, 2), (1, 3), (0, 3)][:n-22], 20):
            for i in pair:
                g[i] |= 1 << j
                g[j] |= 1 << i
        assert placed(g)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    positive()
    with Replay(sys.argv[1]) as engine:
        order27(engine)
        order24(engine)
    order25()
