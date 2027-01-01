"""Contact bounds on passing layers at five and six blanks."""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from blank_limits import current as before
from six_places import gain
from triple_partitions import external_pass


def current(e):
    for t, p, s in before(e):
        if (e == 128 and t >= 5 and s < 40) or (t == 6 and p > 20):
            continue
        # The new condition on (5,21,39) needs the graph and labels.
        yield t, p, s


def six():
    for e in range(126, 131):
        for q in range(8):
            # With no double the seven remaining labels have size 3 or 4.
            s = 21 + 3*(7-q) + 4*q
            if q*(264-2*e) + 4*e + 4*(s+12+21) > 816:
                continue
            assert q == 0 and s == 42 and s+12+21 == 75
            if e >= 128:
                # Each triple must meet another, while the induced
                # maximum degree is one. Its degree sum would be odd.
                assert not any(2*m == 7 for m in range(22))
            else:
                assert (6, 21, s) not in set(before(e))
    print('six blanks, 21 private vertices, doubles excluded, no surviving counts')


def five():
    for d in range(5, 9):
        for i in range(10-d):
            cost = 3*(i == 4) + (i == 3 and d == 6)
            assert gain(i, d) == 2*cost + (8-d)*(i <= 1)*(7 if i == 0 else 3)
    assert 33-2+4*3 > 36  # No quad.
    widths = set()
    for q, bill, w, deficit in product(range(3), range(33, 59), range(0, 51, 2), range(9)):
        if bill-2+4*q+6*deficit <= w < bill+2+4*q:
            assert deficit == 0
            # At degree eight on all blanks P-R is even.
            if bill % 2 == 0:
                widths.add(w-(bill-2+4*q))
    assert widths == {0, 2}
    print('two triples, exterior deficit zero, even weight surplus', sorted(widths))


def census():
    removed = {128: {(5, 20, 39), (6, 21, 41)}, 129: {(6, 21, 41)}}
    source, external = [], []
    for e in range(126, 131):
        old, new = set(before(e)), set(current(e))
        assert new <= old and old-new == removed.get(e, set())
        assert all(external_pass(v) for v in old-new)
        assert all(t != 6 or p <= 20 for t, p, s in new)
        if e <= 128:
            assert all(t < 5 or s >= 40 for t, p, s in new)
        assert ((5, 21, 39) in new) == (e >= 129)
        source.append(len(new))
        external.append(sum(map(external_pass, new)))
        print(e, 'removed', sorted(old-new), 'still external', sorted(v for v in new if not external_pass(v)))
    assert source == [401, 389, 306, 200, 94] and sum(source) == 1390
    assert external == [400, 387, 304, 199, 94] and sum(external) == 1384
    print('source', source, sum(source), 'external', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    six()
    five()
    census()
