"""Check the degree subfamilies against the core stream and join their images."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from full94 import digest
from merge99 import CORES
from ranges96 import rows


def merge(d):
    assert digest(d/'1834.cores') == CORES[18][2]
    assert digest(d/'both.g') == 'cbdcbf96817713c3a486791035767602fe9cc38e39c7711193e0ab0cf8f8b467'
    taken = Counter()
    with (d/'1834.cores').open('rb') as f:
        for i, line in enumerate(f):
            degrees = [int(x).bit_count() for x in line.split()]
            assert len(degrees)==18 and 1 <= min(degrees) and max(degrees) <= 6
            taken[i<2048, 1 in degrees, degrees.count(2)>=3, degrees.count(6)>=2] += 1
    assert sum(taken.values()) == 160573
    counts = [sum(n for flags, n in taken.items() if flags[j]) for j in range(4)]
    assert counts == [2048, 62, 1511, 1025]
    assert sum(n for flags, n in taken.items() if any(flags[2:])) == 2498
    rest = taken[False,False,False,False]
    print('prefix, leaf, three twos, two sixes', *counts, 'covered', 160573-rest,
          'remaining', rest, file=sys.stderr)
    span, size, totals = (d/'extreme.log').read_text().splitlines()
    assert span == '18/34 range 0 160573 of 160573' and size == 'extreme inputs 2498'
    a, b, c = (int(x) for x in totals.split() if x.isdecimal())
    assert totals == f'spoke checks {a} assigned lists {b} tables {c}' and c <= b <= a
    images = dict(rows(str(d/'both'), 40812))
    images.update(rows(str(d/'extreme'), c))
    print('extreme', a, b, c, 'shared tables', 40812+c-len(images),
          'union', len(images), file=sys.stderr)
    for g in sorted(images):
        sys.stdout.buffer.write(images[g])


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit('use combined99.py scratch > scratch/combined.g')
    merge(Path(sys.argv[1]))
