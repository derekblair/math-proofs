"""Check outputs of spokes94.cpp and compare every accepted graph with base34.

Use --control to print six known cuts, then --sample on these cuts or
another partial stream. Sample mode makes no claim of exhaustive coverage.
"""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from floor129 import stored
from floor_extensions import canonical_order, vertices
from tight_chain import build

BASE = stored('34', 'base34')


def cuts():
    for i, row in enumerate(BASE):
        if row.bit_count() != 8 or sum(BASE[j].bit_count() for j in vertices(row)) != 62:
            continue
        keep = [x for x in range(34) if i != x and not row >> x & 1]

        def project(x):
            return sum((BASE[x] >> j & 1) << k for k, j in enumerate(keep))

        yield tuple(map(project, keep)), tuple(sorted(map(project, vertices(row))))


def targets():
    # All additions have endpoints of degree seven in the base.
    low = [i for i, m in enumerate(BASE) if m.bit_count() == 7]
    assert len(low) == 14 and all(7 <= m.bit_count() <= 8 for m in BASE)
    edges = [(i, j) for i, j in combinations(low, 2)
             if not BASE[i] >> j & 1 and not BASE[i] & BASE[j]]
    assert len(edges) == 13
    result = {}
    for r in range(3):
        for extra in combinations(edges, r):
            if len({x for edge in extra for x in edge}) != 2*r:
                continue
            g = list(BASE)
            for i, j in extra:
                g[i] |= 1 << j
                g[j] |= 1 << i
            key, order = canonical_order(g)
            result[key] = order
    return result


def compare(tables, accepted, progress, control=False, seen=None):
    models = targets()
    tested = defaultdict(set)
    with open(accepted) as stream:
        for line in stream:
            i, *rows = map(int, line.split())
            assert len(rows) == 8 and rows == sorted(rows)
            assert 54 <= sum(v.bit_count() for v in rows) <= 56
            assert tuple(rows) not in tested[i]
            tested[i].add(tuple(rows))
    n, candidates, lists, count = map(int, Path(progress).read_text().splitlines()[-1].split())
    assert 0 <= len(tested) <= candidates <= min(lists, n)
    assert sum(len(entries) for entries in tested.values()) == count
    assert all(0 <= i < n for i in tested)
    known = list(cuts())
    assert len(known) == 6
    if control:
        assert (n, candidates, lists, count) == (6, 6, 24, 54)
    hits = Counter()
    with open(tables) as stream:
        total = 0
        for i, line in enumerate(stream):
            total += 1
            if i not in tested:
                continue
            g = tuple(map(int, line.split()))
            assert len(g) == 25
            if control:
                assert known[i][0] == g and known[i][1] in tested[i]
            for rows in sorted(tested[i]):
                graph = build(g, rows)
                key, order = canonical_order(graph)
                assert key in models, (i, rows, key)
                if seen is not None:
                    seen[0].add(key)
                    seen[1].add(canonical_order(g)[0])
                image = dict(zip(models[key], order, strict=True))
                assert len(set(image.values())) == len(image) == 34
                # Check every directed base edge on the original numbering.
                for v in range(34):
                    assert all(graph[image[v]] >> image[w] & 1 for w in vertices(BASE[v]))
                hits[sum(m.bit_count() for m in graph)//2] += 1
    assert total == n
    print('tables, with cliques, cliques, lists', n, candidates, lists, count)
    print('containing base34 at 129, 130, 131', *(hits[e] for e in range(129, 132)))
    return n, candidates, lists, count


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    if sys.argv[1:] == ['--control']:
        for table, _ in cuts():
            print(*table)
    elif len(sys.argv) == 5 and sys.argv[1] in ('--sample', '--check-control'):
        compare(*sys.argv[2:], control=sys.argv[1] == '--check-control')
    else:
        raise SystemExit('use --control or (--check-control | --sample) tables accepted progress')
