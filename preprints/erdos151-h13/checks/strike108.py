"""Exact budget of 48 after a degree-seven deletion with 76 edges.

For each enlarged pack test every possible shrinkage to 48 entries.
A 49-entry pack needs just one edge removed. For each possible edge
we may discard it if an independent seven misses both neighborhoods.
All remaining order-34 images must have an eight leaving less than 69.
"""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from floor_extensions import vertices, valid
from tight_chain import build


def independent(g, pool, k):
    if not k:
        return True
    while pool.bit_count() >= k:
        bit = pool & -pool
        pool ^= bit
        if independent(g, pool & ~g[bit.bit_length()-1], k-1):
            return True
    return False


def test(lines):
    full = (1 << 34)-1
    sizes, cuts = Counter(), Counter()
    for raw in lines:
        data = tuple(map(int, raw.split()))
        table, rows = data[:26], data[26:]
        assert len(rows) == 7
        size = sum(r.bit_count() for r in rows)
        sizes[size] += 1
        if size < 48:
            continue
        graph = build(table, rows)
        assert len(graph) == 34 and valid(graph, 8, 83+size)
        assert size <= 49
        candidates = []
        if size == 48:
            candidates.append(graph)
        else:
            for i, row in enumerate(rows, 26):
                for v in vertices(row):
                    if independent(graph, full & ~(graph[i] | graph[v]), 7):
                        continue
                    g = list(graph)
                    g[i] ^= 1 << v
                    g[v] ^= 1 << i
                    candidates.append(g)
        for g in candidates:
            assert sum(r.bit_count() for r in g) == 262
            values = []
            for i, r in enumerate(g):
                if r.bit_count() == 8:
                    left = full ^ (r | (1 << i))
                    values.append(sum((g[j] & left).bit_count() for j in vertices(left))//2)
            cuts[min(values)] += 1
    print('enlarged entries and multiplicities',sorted(sizes.items()))
    print('minimum cut at an eight and multiplicities',sorted(cuts.items()))
    assert max(cuts,default=0) < 69


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    test(sys.stdin)
