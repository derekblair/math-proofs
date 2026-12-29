"""Check all ten score windows and the nine completed inner stages.

Takes the diagnostic stream from restore94.cpp. The optional outer stage
is ignored. No conclusion on completed 25/68 graphs is inferred.
"""
from hashlib import sha256
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from seeds95 import JOBS, branches, tables
from floor_extensions import independent_sets
from cut66 import FAMILY


def empty17():
    # On the unique 13/15 input, a five missed by two rows would
    # extend to an independent seven. Allow equal rows and the empty row.
    g, = tables(13, 15)
    sets = independent_sets(g, 6)
    assert list(map(len, sets)) == [1, 13, 63, 142, 150, 60, 0]
    tags = [[sum(1 << k for k, five in enumerate(sets[5]) if not row & five)
             for row in group] for group in sets]
    for a in range(3):
        for b in range(a, (6-a)//2+1):
            for x in tags[a]:
                for y in tags[b]:
                    if not x & y:
                        assert all(z & (x | y) for z in tags[6-a-b])


def check(path):
    empty17()
    names = ['first17', 'first18', 'inner', 'atMinimum', 'next25', 'next26',
             'middle33', 'middle34', 'middle', 'outer']
    sizes = [45, 375, 1588, 0, 2, 30, 8652, 160573, 172534]
    data = Path(path).read_bytes().partition(b'25 17 24 ')[0]
    assert sha256(data).hexdigest() == '3ac4c947d611484d92b6efdd85d35450d1aca4b345ead765ce1fc9775203237d'
    log = iter(data.decode('ascii').splitlines())
    generated = {}
    print('order edges branches lists minimum outputs')
    for job, name in zip(JOBS, names, strict=True):
        n, e, k, a = job
        file = 'RamseyWindow94.lean' if name in ('inner', 'middle') else 'RamseyWindow95.lean'
        source = (FAMILY / file).read_text().split('def '+name+' :', 1)[1].split(']', 1)[0]
        entries = [(int(d), int(c)) for d, c in re.findall(r'\((\d+),(\d+)\)', source)]
        cuts = branches(n, e, k, a)
        assert sorted((n-1-q, c) for q, c in cuts) == entries
        if n == 25:
            assert len(cuts) == 13 and [p for p in cuts if generated.get(p) == 0] == [(17, 24)]
            print(n, e, len(cuts), 'nonempty inputs', len(cuts)-1)
            break
        total = minimum = 0
        for q, c in cuts:
            order, inner, edges, count, lists, low, unique = map(int, next(log).split())
            assert (order, inner, edges) == (n, q, c)
            assert count == generated.get((q, c), count)
            assert 0 <= unique <= low <= lists
            total += lists
            minimum += low
        size = sizes[len(generated)]
        assert next(log) == f'{n} total {size}'
        generated[n, e] = size
        print(n, e, len(cuts), total, minimum, size)
    assert next(log, None) is None
    for d in range(5, 9):
        assert d*min(2, 8-d)+7*d+11*(d == 5)+2*(d == 6) == 56
        for c in range([93, 84, 76, 68][d-5], 131):
            assert (2*c+2*d*d+2*(d == 8 and c == 68) >=
                    16*d+138+18*(d == 5)+6*(d == 6))
    assert 34*138+16*260-34*260 == 12
    assert 34*56-7*260-2*34 == 16


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    check(sys.argv[1])
