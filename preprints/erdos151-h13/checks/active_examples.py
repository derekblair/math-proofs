"""Check the positive controls straight from their Lean masks."""
from itertools import combinations
from pathlib import Path
import re

SOURCE = Path(__file__).resolve().parents[3] / 'lean/MathProofs/Erdos151/RamseyActiveExamples.lean'


def check(body, n, cap, size):
    graph = tuple(map(int, re.findall(r'\d+', body)))
    assert len(graph) == n and all(0 <= m < 1 << n for m in graph)
    assert sum(m.bit_count() for m in graph) == 2 * size
    for x, m in enumerate(graph):
        assert not m >> x & 1
        for y, r in enumerate(graph):
            assert (m >> y & 1) == (r >> x & 1)
            if m >> y & 1:
                assert not m & r
    tested = 0
    for subset in combinations(range(n), cap+1):
        tested += 1
        assert any(graph[x] >> y & 1 for x, y in combinations(subset, 2))
    print(n, 'vertices', size, 'edges', tested, 'subsets of size', cap+1)


def main():
    source = SOURCE.read_text()
    for n, cap, size in ((22, 6, 60), (25, 7, 65), (26, 7, 73)):
        body = source.split(f'bitGraph {n}', 1)[1].split('[', 1)[1].split(']', 1)[0]
        check(body, n, cap, size)
    early = SOURCE.with_name('RamseyEarlierExamples.lean').read_text()
    masks = SOURCE.with_name('RamseyPackLower.lean').read_text()
    for n, size in ((17, 25), (18, 30)):
        name = f'mask{n}_{size}_0'
        assert f'bitGraph {n} {name}' in early
        body = masks.split(f'def {name} : List ℕ := [', 1)[1].split(']', 1)[0]
        check(body, n, 6, size)
    for n, size in ((22, 42), (23, 49), (24, 56)):
        body = early.split(f'bitGraph {n}', 1)[1].split('[', 1)[1].split(']', 1)[0]
        check(body, n, 7, size)


if __name__ == '__main__':
    main()
