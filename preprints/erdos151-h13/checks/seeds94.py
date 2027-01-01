"""Inputs for restore94.cpp. Only the images of the small covers are needed."""
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut66 import source, FAMILY
from floor_extensions import graphs, valid
from floor127 import departures


def tables(q, c):
    if q <= 10:
        return graphs(4, q, c)
    if (q, c) == (18, 32):
        masks = []
        for path in sorted(FAMILY.glob('RamseyLocal66Mask[0-9]*.lean')):
            for i, raw in re.findall(r'def base(\d+) : Graph := \[([\d, ]+)\]', path.read_text()):
                assert int(i) == len(masks)
                masks.append(tuple(map(int, raw.split(','))))
        assert len(masks) == 382
        return masks
    return source(q, c).values()


def windows():
    # The score is 2c+2d^2-ad. Choose a root minimizing this score.
    jobs = [(14, 23, 4, 8, [4, 7, 10, 15, 20, 26]),
            (19, 40, 5, 5, [11, 15, 20, 25, 32, 38]),
            (25, 67, 6, 6, [24, 30, 37, 44, 51, 57, 66])]
    generated = set()
    for n, e, k, a, lower in jobs:
        floors = dict(enumerate(lower, n-k-2))
        b = 2*e*(n-a)//n+1
        pairs = {(q, c) for q, f in floors.items() for c in range(f, q*k//2+1)
                 if 2*c+2*(n-1-q)**2 < a*(n-1-q)+b}
        if k >= 5:
            assert pairs == departures(n, e, k, a, b, floors)
        print(n, e, k, a, len(pairs))
        for q, c in sorted(pairs):
            if (q, c) in generated:
                print(q, c, -1)
                continue
            data = list(tables(q, c))
            assert data and len(data) == len(set(data))
            assert all(len(g) == q and sum(x.bit_count() for x in g) == 2*c for g in data)
            if k == 4:
                assert all(valid(g, 4, c) for g in data)
            print(q, c, len(data))
            for g in data:
                print(*g)
        generated.add((n, e))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    windows()
