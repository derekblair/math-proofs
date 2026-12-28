"""Supporting lines, short-row bounds and counts after the 74-edge test.

Run cut74.py separately for the graph searches in the two windows.
"""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut74 import LEAVES, MIDDLE
from leaf_five import current as before
from triple_partitions import external_pass


def departures(n, e, k, a, b, floors):
    # k is the cap after deletion. Higher orders exceed the cutoff.
    assert (n-a)*2*e < n*b
    assert sorted(floors) == list(range(n-k-2, {5: 18, 6: 24}[k]))
    return {(q, c) for q, low in floors.items() for c in range(low, min(e, q*k//2)+1)
            if 2*c+2*(n-q-1)**2 < a*(n-q-1)+b}


def lines():
    inner = departures(20, 46, 5, 7, 60, {13: 15, 14: 20, 15: 25, 16: 32, 17: 38})
    outer = departures(26, 74, 6, 6, 114, {18: 30, 19: 37, 20: 44, 21: 51, 22: 57, 23: 66})
    assert inner == set(LEAVES) and outer == set(MIDDLE)
    print('20/46', sorted(inner))
    print('26/74', sorted(outer))
    assert 74-46-5 == 23
    floors = {5: 93, 6: 83, 7: 74, 8: 65}
    slack = {d: 2*c+2*d*d-10*d-178 for d, c in floors.items()}
    assert slack == {5: 8, 6: 0, 7: -2, 8: 0}
    deficit = 34*178-(34-10)*252
    assert deficit == 4
    assert all(2*(c+(d == 7))+2*d*d >= 10*d+178 for d, c in floors.items())
    assert next(e for e in range(200) if (34-10)*2*e >= 34*178) == 127
    print('slack', slack, 'required cuts', deficit//2, 'floor', 127)


def other_tests():
    # The 80-edge pocket cut has four centers of degree seven.
    size, edges = 26-4-7, 80-4*7
    need = min(j+2*(size-j) for j in range(8))
    assert (size, need, edges-need, need-(7-1)) == (15, 23, 29, 17)
    print('pocket size, contacts, edge ceiling, pair contacts', size, need, edges-need, need-6)
    for i in range(7):
        for d in range(9):
            if d+i <= 9:
                assert 9-d-max(1, i) == 9-d-i-(i == 0) >= 0
    for t, p, s in [(2, 24, 40), (3, 23, 39), (3, 24, 39)]:
        assert 2*132+s+t == 9*34
        excess = s+2*t+p-68
        assert excess in (0, 1)
        hist = (excess, 34-t-p-excess, t+p)
        assert sum((6+i)*v for i, v in enumerate(hist)) == 264
        print('132', (t, p, s), 'degree counts', hist)


def current(e):
    if e >= 127:
        yield from before(e)


def census():
    source, external = [], []
    for e in range(126, 131):
        old, new = set(before(e)), set(current(e))
        if e == 126:
            assert not new and len(old) == 313 and sum(map(external_pass, old)) == 312
            by_excess = Counter(s+2*t+p-68 for t, p, s in old)
            assert by_excess == {0: 70, 1: 67, 2: 64, 3: 59, 4: 53}
            print('removed at 126 by excess', sorted(by_excess.items()))
        else:
            assert new == old
        source.append(len(new))
        external.append(sum(map(external_pass, new)))
    assert source == [0, 369, 293, 194, 91] and sum(source) == 947
    assert external == [0, 367, 291, 193, 91] and sum(external) == 942
    print('source', source, sum(source), 'external', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    lines()
    other_tests()
    census()
