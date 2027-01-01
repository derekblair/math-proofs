"""Reverse every minimum of the 19/40 priority output, then test the spokes again.

Use the exact core cache, the distinct stream from forty97.py, the first
two original prefixes and all the remaining restricted prefixes in order.
The comparison concerns the returned graphs. Exhaustion of the forward
search still rests on the enumerators.
"""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from floor_extensions import canonical, independent_sets, vertices
from forty97 import minimum, original
from ranges96 import rows
from seven66 import avoiding, maximal, pack


def renumber(graph):
    """All orders giving the number94.hpp minimum on 19 vertices.

    With degree at most six and only 19 colors, 3-bit digits suffice
    for the neighbor counts, the last color being most significant.
    """
    def visit(cells):
        while True:
            masks = [sum(1 << x for x in cell) for cell in reversed(cells)]
            split = []
            for cell in cells:
                parts = defaultdict(list)
                for x in cell:
                    key = tuple((graph[x] & mask).bit_count() for mask in masks)
                    parts[key].append(x)
                split.extend(parts[key] for key in sorted(parts))
            if len(split) == len(cells):
                break
            cells = split
        choices = [(len(c), i) for i, c in enumerate(cells) if len(c) > 1]
        if not choices:
            order = [c[0] for c in cells]
            yield tuple(project(graph[x], order) for x in order), order
        else:
            _, i = min(choices)
            for x in cells[i]:
                rest = [w for w in cells[i] if w != x]
                yield from visit(cells[:i] + [rest] + cells[i+1:] + [[x]])

    assert len(graph) == 19 and all(r.bit_count() <= 6 for r in graph)
    all_orders = list(visit([list(range(19))]))
    best = min(g for g, _ in all_orders)
    return best, [order for g, order in all_orders if g == best]


def project(mask, order):
    return sum(1 << j for j, x in enumerate(order) if mask >> x & 1)


def reverse(cache, tables):
    seen = set()
    roots = 0
    result = {}
    for g in tables:
        key = canonical(g)
        assert key not in seen
        seen.add(key)
        sets = independent_sets(g, 8)
        assert not sets[8]
        pool = [r for group in sets for r in group if maximal(g, r)]
        tags = list(avoiding(pool, sets[7], 25))
        assert all(tags) and next(pack(tags, 8), None) is None
        degree = [a.bit_count() for a in g]
        count = 0
        for root, hood in enumerate(g):
            if degree[root] != 5 or sum(degree[x] for x in vertices(hood)) != 28:
                continue
            roots += 1
            count += 1
            inner = [x for x in range(25) if x != root and not hood >> x & 1]
            core, orders = renumber([project(g[x], inner) for x in inner])
            idx = cache[core]
            for order in orders:
                perm = [inner[x] for x in order]
                rows = tuple(sorted(project(g[x], perm) for x in vertices(hood)))
                assert sum(m.bit_count() for m in rows) == 23
                assert result.setdefault((idx, rows), g) == g
        assert count == minimum(g)
    print('tables', len(seen), 'enlarged lists', 0, 'roots', roots,
          'restorations', len(result), 'cores', len(set(i for i, _ in result)))
    return result


def run(cores, full, prefixes):
    with open(cores, 'rb') as f:
        cache = {tuple(map(int, line.split())): i for i, line in enumerate(f)}
    assert len(cache) == 172534 and list(cache) == sorted(cache)
    with open(full, 'rb') as f:
        tables = [tuple(map(int, line.split())) for line in f]
    assert len(tables) == 251
    result = reverse(cache, tables)
    start = 0
    stats = Counter()
    for j, prefix in enumerate(prefixes):
        lines = Path(prefix + '.log').read_text().splitlines()
        head = lines[-3 if j < 2 else 0].split()
        assert head[0] == 'range' and int(head[1]) == start
        end = int(head[2])
        assert start < end <= len(cache)
        selected = [g for (i, _), g in result.items() if start <= i < end]
        if j < 2:
            expected = original(prefix, (92, 11223)[j])
            print('initial range', start, end, 'restorations', len(selected))
        else:
            words = lines[1].split()
            assert len(selected) == int(words[5])
            expected = rows(prefix, int(words[7]))
        assert sorted(set(selected)) == [g for g, _ in expected]
        stats['ranges'] += 1
        stats['lists'] += len(selected)
        stats['numbered'] += len(set(selected))
        start = end
    assert start == len(cache)
    print(dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('cores')
    p.add_argument('full')
    p.add_argument('prefixes', nargs='+')
    a = p.parse_args()
    run(a.cores, a.full, a.prefixes)
