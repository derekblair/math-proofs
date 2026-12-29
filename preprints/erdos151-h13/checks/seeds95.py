"""Generate all the minimum-score branches needed for a 25/68 cut."""
import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from floor_extensions import FLOORS, valid
from seeds94 import tables

JOBS = [(13, 17, 4, 5), (13, 18, 4, 5), (14, 23, 4, 8),
        (17, 24, 5, 2), (17, 25, 5, 2), (17, 26, 5, 2),
        (18, 33, 5, 3), (18, 34, 5, 3), (19, 40, 5, 5), (25, 68, 6, 10)]
SIX = [24, 30, 37, 44, 51, 57, 66]


def branches(n, e, k, a):
    first = n-k-2
    lower = SIX if k == 6 else FLOORS[k][first:]
    assert first+len(lower) == {4: 14, 5: 18, 6: 24}[k]
    pairs = []
    for q, low in enumerate(lower, first):
        d = n-1-q
        for c in range(low, min(q*k//2, e)+1):
            if n*(2*c+2*d*d-a*d) <= (n-a)*2*e:
                assert 0 <= e-c-d <= k*d
                pairs.append((q, c))
    return pairs


def emit(only17=False):
    known = set()
    for job in JOBS:
        n, e, k, a = job
        if only17 and n in (18, 19):
            continue
        pairs = branches(*job)
        if only17 and n == 25:
            pairs = [(q, c) for q, c in pairs if q == 17]
            assert pairs == [(17, 24), (17, 25), (17, 26)]
        print(*job, len(pairs))
        for q, c in pairs:
            if (q, c) in known:
                print(q, c, -1)
                continue
            data = list(tables(q, c))
            assert data and len(data) == len(set(data))
            for g in data:
                assert len(g) == q and sum(m.bit_count() for m in g) == 2*c
                if k == 4:
                    assert valid(g, k, c)
            print(q, c, len(data))
            for g in data:
                print(*g)
            known.add((q, c))
        assert (n, e) not in known
        known.add((n, e))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only17', action='store_true',
                        help='only restore the three outer branches on 17-vertex inputs')
    emit(parser.parse_args().only17)
