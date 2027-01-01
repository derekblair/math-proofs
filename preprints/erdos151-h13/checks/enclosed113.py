"""Check enclosure of enlarged eight-row restorations on the 25/67 and 25/68 controls.

In a cap-eight graph enclosed by U, the edges whose deletion creates an
independent nine are exactly the base edges. The nine-point witnesses in U
force these edges and deleting any other edge still leaves the base.
We use this observation to find maps, then check both inclusions explicitly.
The two reverse catalogues do not supply forward coverage.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from critical106 import ROWS, TABLE
from envelope113 import BASE, envelope, nine, source
from floor_extensions import canonical_order, independent_sets, valid
from full94 import reverse
from seven66 import avoiding, maximal, pack
from sparse110 import layouts
from tight_chain import build


PAIRS = tuple(combinations(range(34), 2))


def critical(g):
    # After deleting ij, an independent nine must contain i and j. Search
    # for seven independent vertices outside both open neighborhoods.
    rows = [0] * 34
    for i, j in PAIRS:
        if g[i] >> j & 1:
            t = nine(g, i, j)
            if t is None:
                continue
            assert len(set(t)) == 9
            assert [(x, y) for x, y in combinations(t, 2) if g[x] >> y & 1] == [(i, j)]
            rows[i] |= 1 << j
            rows[j] |= 1 << i
    return tuple(rows)


def run(tables, e, upper, catalog=None):
    reference, base_order = canonical_order(BASE)
    exceptions = {canonical_order(build(TABLE, rows))[0] for rows in ROWS}
    assert len(exceptions) == 2
    counts, enclosed, outside, images = Counter(), Counter(), Counter(), set()
    reached = set()
    digest = sha256()
    for index, table in enumerate(tables):
        assert len(table) == 25 and valid(table, 7, e)
        sets = independent_sets(table, 7)
        masks = sorted(m for group in sets for m in group if maximal(table, m))
        tags = list(avoiding(masks, sets[7], 25))
        assert all(tags)  # no repetition can pass the pair test
        for positions in pack(tags, 8):
            counts['packs'] += 1
            rows = tuple(masks[i] for i in positions)
            # Test the enlarged rows directly, without determining forced bits.
            if any(k + sum(not r & m for r in rows) > 8
                   for k, group in enumerate(sets) for m in group):
                counts['rejected'] += 1
                continue
            g = build(table, rows)
            size = e + 8 + sum(r.bit_count() for r in rows)
            assert len(g) == 34 and size == e + 64 and valid(g, 8, size)
            reached.add(index)
            core = critical(g)
            forced = sum(r.bit_count() for r in core) // 2
            key, order = canonical_order(core)
            if key == reference:
                image = dict(zip(base_order, order, strict=True))
                permutation = tuple(image[i] for i in range(34))
                assert sorted(permutation) == list(range(34))
                for i, x in enumerate(permutation):
                    mask = sum(((g[x] >> y) & 1) << j for j, y in enumerate(permutation))
                    assert BASE[i] & ~mask == mask & ~upper[i] == 0
                assert forced == 129
                enclosed[size] += 1
                images.add(canonical_order(g)[0])
                if catalog is not None:
                    numbered = tuple(sum(((g[x] >> y) & 1) << j for j,y in enumerate(permutation))
                                     for x in permutation)
                    catalog[canonical_order(g)[0]] = numbered
            else:
                assert size == forced == 132 and key in exceptions, (e, index, rows, size, forced)
                assert core == g
                outside[index, sorted(exceptions).index(key)] += 1
                permutation = ()
            digest.update(f'{index} {rows} {size} {forced} {permutation}\n'.encode())
    assert reached == set(range(len(tables)))
    assert len(images) == {67: 7, 68: 32}[e]
    if e == 68:
        assert outside == {(14, 0): 1, (14, 1): 2, (16, 0): 1}
    print(f'25/{e} layouts, packs, rejected', len(tables), counts['packs'], counts['rejected'])
    print('Enclosed by edge count', sorted(enclosed.items()), 'distinct images', len(images))
    print('All 132 edges critical by (layout, critical graph)', sorted(outside.items()))
    print('Passing packs and maps SHA-256', digest.hexdigest())
    return len(tables), counts['packs'], counts['rejected'], sum(enclosed.values()), sum(outside.values())


def main():
    upper = envelope()
    assert valid(BASE, 8, 129)
    assert critical(upper) == tuple(BASE)
    print('Envelope witness data SHA-256', sha256(source().encode()).hexdigest())
    _, cuts = reverse()
    assert run(sorted(cuts), 67, upper) == (5, 9, 1, 8, 0)
    assert run(layouts(), 68, upper) == (31, 92, 30, 58, 4)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit('usage: python3 -IB enclosed113.py')
    main()
