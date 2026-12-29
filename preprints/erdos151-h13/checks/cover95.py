"""Positive controls for eight rows on 25/68. No coverage claim.

Generate every degree-eight deletion leaving 68 edges on each legal
one-edge extension of base34. Check that its original rows are recovered.
"""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cover94 import BASE, targets
from floor129 import force
from floor_extensions import canonical_order, independent_sets, vertices
from tight_chain import build


def controls():
    low = [i for i, m in enumerate(BASE) if m.bit_count() == 7]
    additions = 0
    for i, j in combinations(low, 2):
        if BASE[i] >> j & 1 or BASE[i] & BASE[j]:
            continue
        g = list(BASE)
        g[i] |= 1 << j
        g[j] |= 1 << i
        additions += 1
        for v, row in enumerate(g):
            if row.bit_count() != 8 or sum(g[w].bit_count() for w in vertices(row)) != 62:
                continue
            keep = [x for x in range(34) if v != x and not row >> x & 1]

            def project(x):
                return sum((g[x] >> k & 1) << a for a, k in enumerate(keep))

            cut = tuple(map(project, keep))
            rows = tuple(sorted(map(project, vertices(row))))
            assert len(cut) == 25 and sum(m.bit_count() for m in cut) == 136
            assert sum(m.bit_count() for m in rows) == 54
            yield cut, rows
    assert additions == 13


def check(tables, accepted, progress, control):
    known = list(controls()) if control else []
    n, candidates, lists, count = map(int, Path(progress).read_text().splitlines()[-1].split())
    tested = defaultdict(set)
    with open(accepted) as stream:
        for line in stream:
            i, *rows = map(int, line.split())
            assert 0 <= i < n and len(rows) == 8 and rows == sorted(rows)
            assert tuple(rows) not in tested[i]
            tested[i].add(tuple(rows))
    assert sum(map(len, tested.values())) == count
    assert 0 <= len(tested) <= candidates <= min(n, lists)
    models = targets()
    totals = Counter()
    images = set()
    with open(tables) as stream:
        total = 0
        for i, line in enumerate(stream):
            total += 1
            g = tuple(map(int, line.split()))
            assert len(g) == 25 and sum(r.bit_count() for r in g) == 136
            if control:
                assert known[i][0] == g and known[i][1] in tested[i]
            if i not in tested:
                continue
            sets = independent_sets(g, 7)
            for rows in tested[i]:
                assert all(r in sets[r.bit_count()] for r in rows)
                assert force(rows, sets) is not None
                entries = sum(m.bit_count() for m in rows)
                assert 54 <= entries <= 56
                totals[76+entries] += 1
                if entries != 54:
                    continue
                graph = build(g, rows)
                key, order = canonical_order(graph)
                if key not in models:
                    print('requires separate inspection', i, rows)
                    continue
                image = dict(zip(models[key], order, strict=True))
                assert len(set(image.values())) == len(image) == 34
                for v in range(34):
                    assert all(graph[image[v]] >> image[w] & 1 for w in vertices(BASE[v]))
                images.add(key)
                totals['copy'] += 1
    assert total == n
    if control:
        assert n == len(known) > 0 and totals['copy'] >= n
    print('tables, with cliques, cliques, lists', n, candidates, lists, count)
    print('lists at 130, 131, 132', *(totals[e] for e in range(130, 133)))
    print('verified copies at 130, distinct tables after renumbering', totals['copy'], len(images))
    return totals[130], totals["copy"]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    if sys.argv[1:] == ['--control']:
        for graph, _ in controls():
            print(*graph)
    elif len(sys.argv) == 5 and sys.argv[1] in ('--check-control', '--sample'):
        check(*sys.argv[2:], control=sys.argv[1] == '--check-control')
    else:
        raise SystemExit(__doc__)
