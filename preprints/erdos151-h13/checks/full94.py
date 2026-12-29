"""Check the entire 25/67 stream and compare the two constructions.

Arguments name the seed stream, branch log, restored tables, sorted
accepted rows and cumulative spoke counts, in this order.
"""
from collections import Counter, defaultdict
from itertools import combinations
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cover94 import compare, targets
from floor_extensions import canonical_order, independent_sets, vertices
from floor129 import force
from seven66 import pack, maximal, avoiding


def digest(path):
    h = sha256()
    with open(path, 'rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


def ledger(seeds, counts, tables):
    assert digest(seeds) == 'd25b5971c20722c620ec7dae2e94e0fe50815b3a965158aa1916f2ff162ee01e'
    assert digest(counts) == 'c09e8ec91ba5d81c5d5b179129b1bccc619f2b5bf6aec2210471e7f0e3d5540d'
    assert digest(tables) == '7be5f1b8a450c2d3237cc20b86b29770baefda8ddf50dfbd1e8eda7f7a478727'
    lines = iter(Path(counts).read_text().splitlines())
    for n, branches, expected in [(14, 7, (29, 69467, 37432, 1588)),
                                  (19, 9, (1896, 3308863, 964629, 172534)),
                                  (25, 10, (194420, 8494351, 1781901, 613285))]:
        cores = lists = kept = 0
        for _ in range(branches):
            order, _, _, inputs, total, minimal, images = map(int, next(lines).split())
            assert order == n and images <= minimal <= total
            cores += inputs
            lists += total
            kept += minimal
        assert next(lines) == f'{n} total {expected[3]}'
        assert (cores, lists, kept) == expected[:3]
        print(n, 'branches, cores, lists, minimum, numbered', branches, *expected)
    assert next(lines, None) is None


def reverse():
    # Start from all extensions of the reference and take every 67 cut.
    # Compare both the whole graphs and the cuts up to relabeling.
    graphs, cuts = set(), set()
    for g in targets():
        e = sum(x.bit_count() for x in g)//2
        for i, row in enumerate(g):
            if row.bit_count() != 8 or e-sum(g[j].bit_count() for j in vertices(row)) != 67:
                continue
            graphs.add(g)
            keep = [j for j in range(34) if i != j and not row >> j & 1]
            sub = tuple(sum((g[k] >> j & 1) << s for s, j in enumerate(keep)) for k in keep)
            cuts.add(canonical_order(sub)[0])
    sizes = Counter(sum(v.bit_count() for v in g)//2 for g in graphs)
    assert sizes == {129: 1, 130: 3, 131: 7} and len(cuts) == 5
    print('distinct 67 cuts, graphs at 129, 130, 131', len(cuts), *(sizes[e] for e in sorted(sizes)))
    return graphs, cuts


def positive(g):
    # Enumerate the independent subsets directly and force indispensable
    # entries before trying each removal of one or two optional entries.
    sets = independent_sets(g, 7)
    masks = sorted(m for ss in sets for m in ss if maximal(g, m))
    tags = list(avoiding(masks, sets[7], 25))
    assert all(tags)
    cliques = passing = 0
    results = set()
    for ids in pack(tags, 8):
        rows = tuple(masks[i] for i in ids)
        cliques += 1
        fixed = force(rows, sets)
        if fixed is None:
            continue
        passing += 1
        optional = [(i, j) for i in range(8) for j in vertices(rows[i] ^ fixed[i])]
        for size in range(sum(r.bit_count() for r in rows)-54+1):
            for deletions in combinations(optional, size):
                actual = list(rows)
                for i, j in deletions:
                    actual[i] ^= 1 << j
                if force(actual, sets) is not None:
                    results.add(tuple(sorted(actual)))
    return results, cliques, passing


def repeat(tables, accepted):
    tested = defaultdict(set)
    with open(accepted) as stream:
        for line in stream:
            i, *rows = map(int, line.split())
            tested[i].add(tuple(rows))
    print('table, signature lists, passing, actual')
    with open(tables) as stream:
        for i, line in enumerate(stream):
            if i not in tested:
                continue
            found, cliques, passing = positive(tuple(map(int, line.split())))
            assert found == tested[i]
            print(i, cliques, passing, len(found))


def full(seeds, counts, tables, accepted, progress):
    ledger(seeds, counts, tables)
    history = [tuple(map(int, line.split())) for line in Path(progress).read_text().splitlines()]
    assert [r[0] for r in history] == list(range(4096, 613285, 4096))+[613285]
    assert all(all(a <= b for a, b in zip(left, right, strict=True))
               for left, right in zip(history, history[1:]))
    seen = set(), set()
    result = compare(tables, accepted, progress, seen=seen)
    assert result == history[-1] == (613285, 1178, 181552, 17)
    assert digest(accepted) == 'f3956baf72714fc834ae0d2151cc7afec450ebcbfb3091fd35315391345fa58e'
    assert digest(progress) == '822e3ead4b1855577467715970a4488a0d64e57cf4f9ac7cb8b8549920092b6d'
    assert reverse() == seen
    repeat(tables, accepted)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    full(*sys.argv[1:])
