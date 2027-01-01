"""Literal obstructions to Test68 132 and hence CutFloor104.Next 56.

Check the first two lists on table 300 of 18/30 in §789 independently of
stream coverage. Optionally compare with the 18/30 output.
"""
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cover94 import BASE
from floor_extensions import independent_sets, valid
from tight_chain import build

TABLE = (2306, 1049601, 102416, 4325472, 16793732, 8397320, 1319176, 531472, 12583489,
         3278112, 16876162, 17924225, 4595844, 17322080, 4661264, 4983812, 10505220,
         17322504, 10539072, 10657920, 12585538, 21824000, 3199240, 18678048, 10628112)
ROWS = ((102513, 530738, 1384473, 2228646, 3163149, 4326501, 8399386, 16794254),
         (102513, 788786, 1384473, 2261410, 3163149, 4326501, 8399386, 16794254))


def check(rows):
    graph = build(TABLE, rows)
    assert len(graph) == 34 and sum(m.bit_count() for m in rows) == 56
    assert all(m >= 0 for m in graph) and valid(graph, 8, 132)
    edges = [(i, j) for i, j in combinations(range(34), 2) if graph[i] >> j & 1]
    assert len(edges) == 132 and graph[33].bit_count() == 8
    cut = {v for v in range(33) if not graph[33] >> v & 1}
    assert cut == set(range(25)) and sum(i in cut and j in cut for i, j in edges) == 68
    sets = independent_sets(graph, 9)
    # A copy would omit an edge. Its ends and a seven missing both
    # neighborhoods would be independent in the copy.
    choices = [sum(not m & (graph[i] | graph[j]) for m in sets[7]) for i, j in edges]
    assert min(choices) > 0
    low = sum(1 << i for i, m in enumerate(graph) if m.bit_count() == 7)
    assert low.bit_count() == 8 and all(7 <= m.bit_count() <= 8 for m in graph)
    degrees = sorted((graph[i] & low).bit_count() for i in range(34) if low >> i & 1)
    assert max(degrees) == 2
    print('independent sets by size', *map(len, sets))
    print('critical edges', len(choices), 'least witnesses', min(choices), 'degrees on sevens', *degrees)
    return len(sets[8])


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) > 2:
        raise SystemExit('usage: python3 -IB critical106.py [path/to/1830]')
    if len(sys.argv) == 2:
        prefix = Path(sys.argv[1])
        assert TABLE == tuple(map(int, prefix.with_suffix('.g').read_text().splitlines()[300].split()))
        lists = [tuple(map(int, line.split()[1:]))
                 for line in prefix.with_suffix('.out').read_text().splitlines() if line.startswith('300 ')]
        assert tuple(lists[:2]) == ROWS
        print('matched table and first two lists at zero-based index 300')
    assert len(BASE) == 34 and valid(BASE, 8, 129)
    print('base34 independent sets by size', *map(len, independent_sets(BASE, 9)))
    assert [check(rows) for rows in ROWS] == [2424, 2412]
    print('Two nonisomorphic counterexamples to the unrestricted 132-edge copy implication.')
