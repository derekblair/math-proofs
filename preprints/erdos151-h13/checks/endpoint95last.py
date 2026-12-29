"""The 25/66 placements when every blank has a unique double neighbor."""
from collections import Counter
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut65 import FAMILY
from floor_extensions import vertices


def census(g, counts):
    # Every label has size at most two. Among the seventeen neighbors
    # at least twelve are private, so at most five have double labels.
    # Marks are independent and taken in increasing order.
    full = (1 << 25)-1
    later = [full ^ ((1 << (i+1))-1) for i in range(25)]
    for a, row in enumerate(g):
        for b in vertices(later[a] & ~row):
            union = row | g[b]
            twice = row & g[b]
            for c in vertices(later[b] & ~union):
                if twice & g[c]:
                    continue
                seen = union | g[c]
                shared = twice | (union & g[c])
                for j in vertices(later[c] & ~seen):
                    if shared & g[j]:
                        continue
                    used = seen | g[j]
                    if used.bit_count() != 17:
                        continue
                    doubles = shared | (seen & g[j])
                    if doubles.bit_count() > 5:
                        continue
                    marks = (1 << a) | (1 << b) | (1 << c) | (1 << j)
                    blanks = full ^ marks ^ used
                    assert blanks.bit_count() == 4
                    if any((g[i] & doubles).bit_count() > 1 for i in vertices(blanks)):
                        continue
                    d = sum((g[i] & blanks).bit_count() for i in vertices(blanks))//2
                    counts[d, doubles.bit_count()] += 1


def positive():
    # Twelve private vertices, five doubles, and four blanks. Fix
    # a placement with two or four blank edges to test both targets.
    for d in (2, 4):
        g = [0]*25
        def edge(i, j):
            g[i] |= 1 << j
            g[j] |= 1 << i
        for i in range(12):
            edge(i//3, i+4)
        for j, pair in enumerate(((0, 1), (0, 2), (1, 2), (1, 3), (2, 3)), 16):
            for i in pair:
                edge(i, j)
        for i in range(d):
            edge(21+i, 21+(i+1)%4)
        test = Counter()
        census(g, test)
        assert test[d, 5] > 0


def check():
    counts = Counter()
    total = 0
    for path in sorted(FAMILY.glob('RamseyLocal66Spoke[0-9]*.lean')):
        for ix, raw in re.findall(r'def table(\d+) : Good Test66 :=\s*⟨\[([\d, ]+)\]',
                                  path.read_text()):
            assert int(ix) == total
            g = tuple(map(int, raw.split(',')))
            assert len(g) == 25 and sum(m.bit_count() for m in g) == 132
            census(g, counts)
            total += 1
    assert total == 21493
    hist = [sum(n for (x, _), n in counts.items() if x == d) for d in range(5)]
    print('25/66 tables and placements by blank edge count', total, *hist)
    assert hist == [0, 243, 70, 16, 0]
    assert counts[2, 5] == 0
    print('two blank edges and five surviving doubles', counts[2, 5])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    positive()
    check()
