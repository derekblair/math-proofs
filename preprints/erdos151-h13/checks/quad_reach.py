"""Test a quad with four blanks, 24 private vertices and 39 incidences."""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from five127 import graphs
from low127 import gain

LABELS = (4, 3, 2, 2, 2, 2)


def check():
    slots = (10-(24-4*4))//2
    assert slots == 1
    values = []
    for n, (edges, nbr) in enumerate(graphs(), start=1):
        if len(nbr[0]) > slots or 1 in nbr[0]:
            continue
        weight = 2*sum((LABELS[x]-1)*(LABELS[y]-1) for x, y in edges)
        values.append((weight, nbr))
    assert n == 5789 and len(values) == 1940 and max(w for w, _ in values) == 24
    print('triangle-free graphs', n, 'after quad slots', len(values))

    # The quad pays six. Equality in the weight bound leaves zero
    # gain elsewhere, forcing degree eight outside the six vertices.
    assert all(gain(i, d) > 0 for i in (0, 1) for d in range(5, 8))
    floor = 10*4+6*4-52+2*gain(4, 5)
    assert floor == 24
    profiles = []
    for degrees in product(*(range(5, 10-i) for i in LABELS)):
        if sum(map(gain, LABELS, degrees)) > 6:
            continue
        assert degrees[:2] == (5, 5)
        mass = 28*8+sum(degrees)
        if mass % 2 == 0:
            profiles.append((degrees, mass//2))
    assert len(profiles) == 41 and max(e for _, e in profiles) == 131
    print('degree profiles at equality', len(profiles))

    # The two fives share no neighbor. Vertices at distance greater
    # than two have degree at most seven, so all are in the support.
    far = (61-20-(131-93)+1)//2
    assert far == 2
    upper = max(w for w, nbr in values if not nbr[0] & nbr[1] and
                sum(z not in nbr[0] and not nbr[z] & nbr[0] for z in range(1, 6)) >= far)
    assert upper == 22 < floor
    print('distant vertices required', far, 'maximum weight', upper, 'required', floor)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    check()
