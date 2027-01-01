"""Count the sparse long profiles after excluding two triples on eight vertices."""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from contact_limits import current as before
from triple_partitions import external_pass


def current(e):
    for t, p, s in before(e):
        if t == 5 and s == 39 and p > 20:
            continue
        yield t, p, s


def separated():
    # q counts degree-six triples. For q=1 put the five first.
    last = set()
    for q, a, b, c, m in product((1, 2), range(5), range(5), range(3), range(0, 19, 2)):
        z = 6+c-a-b
        w = 4*(a+b)+m
        if z < 0 or c > min(a, b, q) or w < 32+4*q:
            continue
        if (c == 1 and m > 12+2*z) or (c == 2 and m > 8+4*z):
            continue
        if max(a, b) == 4 and m > 12:
            continue
        distinct = w == 32+4*q
        if z == 0 and ((m >= 12 and distinct) or m == 18):
            continue
        if q == 1 and ((a == 4 and m > 6) or (a == 3 and m > 12-4*(c > 0))):
            continue
        if distinct and (max(a, b) > 3 or (c >= 2 and a+b-c > 3)):
            continue
        last.add((q, a, b, c, m))
    assert last == {(1, 2, 3, 0, 16), (1, 2, 3, 1, 16), (1, 2, 3, 0, 18)}
    print('separated with a six before final label and degree tests', sorted(last))


def census():
    source, external = [], []
    for e in range(126, 131):
        old, new = set(before(e)), set(current(e))
        assert new <= old and old-new == ({(5, 21, 39)} if e >= 129 else set())
        assert all(external_pass(v) for v in old-new)
        low = {(t, p) for t, p, s in new if t >= 5 and s == 39}
        assert low == ({(5, 19), (5, 20)} if e >= 129 else set())
        shapes = {(t, p, d, r, k) for t, p in low
                  for d, r, k in product(range(11), repeat=3)
                  if t+p+d+r+k == 34 and p+2*d+3*r+4*k == 39}
        assert shapes == ({(5, 19, 10, 0, 0), (5, 20, 8, 1, 0)} if e >= 129 else set())
        source.append(len(new))
        external.append(sum(map(external_pass, new)))
        print(e, 'removed', sorted(old-new), '39 with at least five blanks', sorted(shapes),
              'still external', sorted(v for v in new if not external_pass(v)))
    assert source == [401, 389, 306, 199, 93] and sum(source) == 1388
    assert external == [400, 387, 304, 198, 93] and sum(external) == 1382
    print('source', source, sum(source), 'external', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    separated()
    census()
