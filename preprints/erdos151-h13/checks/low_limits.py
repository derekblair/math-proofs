"""Replay both tranche 76 list changes and the two 39-incidence inventories."""
from ast import literal_eval
from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from reach_limits import current as before
from six_reach import layouts, passing_degrees, labeled
from triple_partitions import external_pass


def current(e):
    for t, p, s in before(e):
        if e == 127 and t == 4 and s == 39 and p > 22:
            continue
        yield t, p, s


def shapes(rows):
    return {(t, p, d, r, q) for t, p, s in rows if s == 39
            for d, r, q in product(range(11), repeat=3)
            if t+p+d+r+q == 34 and p+2*d+3*r+4*q == s}


def sparse():
    source, external = [], []
    for e in range(126, 131):
        old, new = set(before(e)), set(current(e))
        assert new <= old and old-new == ({(4, 23, 39)} if e == 127 else set())
        assert all(external_pass(v) for v in old-new)
        if e == 127:
            cases = shapes(new)
            assert cases == {(3, 23, 8, 0, 0), (3, 24, 6, 1, 0),
                             (4, 21, 9, 0, 0), (4, 22, 7, 1, 0)}
            print('127 at 39 incidences', sorted(cases))
        source.append(len(new))
        external.append(sum(map(external_pass, new)))
        print(e, 'removed', sorted(old-new), 'external only',
              sorted(v for v in new if not external_pass(v)))
    assert source == [401, 388, 306, 199, 93] and sum(source) == 1387
    assert external == [400, 386, 304, 198, 93] and sum(external) == 1381
    print('source', source, sum(source), 'external', external, sum(external))


def endpoint():
    src = Path(__file__).resolve().parents[3]/'lean/MathProofs/Erdos151/RamseyEndpointLists.lean'
    table = src.read_text().split('def at131 : List Counts :=')[1].split('def at132')[0]
    rows = literal_eval(table.strip())
    assert len(rows) == len(set(rows)) == 42
    deep = {z for z in rows if z[0] < 6 and z[2] >= 39 and z != (5, 24, 39)}
    old = deep-{(5, 23, 39), (5, 22, 39)}
    new = old-{(5, 21, 39)}
    assert (len(deep), len(old), len(new)) == (33, 31, 30)
    # Sections 183 and 192-195. Only the last two exclusions still rely
    # on the external enumerations after removing the two-triple case.
    extra = {(4, 24, 39), (5, 20, 39)}
    assert len(new-extra) == 28 and new-extra == old-extra-{(5, 21, 39)}
    high = shapes(z for z in new if z[0] >= 5)
    assert high == {(5, 19, 10, 0, 0), (5, 20, 8, 1, 0)}
    print('131 removed', sorted(old-new), 'source', len(new), 'external', len(new-extra))
    print('131 at 39 incidences with at least five blanks', sorted(high))
    count = Counter()
    for rows, i, j, reduced, mass, edge in layouts():
        for d in passing_degrees(131, rows, i, j, count):
            assert d == (7,)*6+(6, 6)
            assert not labeled(rows, reduced, mass, edge)
    assert [count[k] for k in ('tested', 'common', 'cuts', 'distance', 'full')] == [14]*5
    print('131 degree assignments', dict(count), 'survivors', 0)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    sparse()
    endpoint()
