"""Check the pair and octet against the numbered tables and the marked trace.

Enumerate four-element subsets directly. A blank is an unmarked vertex
with no marked neighbor. Trace indices start at zero.
"""
from ast import literal_eval
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from floor_extensions import valid
from marks25_113 import FAMILY, TABLE
from pockets109 import isom


def literal(file, name):
    text = (FAMILY / f'Ramsey{file}.lean').read_text()
    body = text.split(f'def {name} ', 1)[1].split(':=', 1)[1].split('set_option', 1)[0]
    return literal_eval(body.strip())


def fours(g, limit, mark=None):
    count, low, exact = 0, Counter(), {}
    for q in combinations(range(len(g)), 4):
        if any(g[i] >> j & 1 for i, j in combinations(q, 2)):
            continue
        count += 1
        degree = sum(g[i].bit_count() for i in q)
        mask = sum(1 << i for i in q)
        blanks = sum(not (row & mask) for row in g) - 4
        if degree <= limit:
            low[blanks] += 1
        if blanks == 2:
            exact[mask] = degree
    assert min(low) >= 3
    assert list(exact) == ([] if mark is None else [mark])
    return count, low, min(exact.values(), default=None)


def image(p, row):
    return sum(1 << j for k, j in enumerate(p) if row >> k & 1)


def report(indices, limit, result):
    count, low, minimum = result
    print(indices, count, limit, sum(low.values()), sorted(low.items()), minimum)


def main():
    source = (FAMILY / 'RamseyLocal66Spoke0958.lean').read_text()
    tables = dict(TABLE.findall(source))
    pair = literal('Pair114', 'pair')
    assert pair == [list(map(int, tables[i].split(','))) for i in ('19166', '19167')]
    print('indices, independent fours, limit, within limit, (blanks, frequency), min sum for two')
    for i, g in enumerate(pair, 19166):
        assert len(g) == 25 and valid(tuple(g), 7, 66)
        report([i], 22, fours(g, 22))

    records = literal('Trace113', 'records')
    assert len(records) == 15
    text = (FAMILY / 'RamseyOctet114.lean').read_text()
    assert 'def table (i : ℕ) := (Trace113.records.getD i ([],0)).1' in text
    reps = [0, 1, 2, 5, 8, 9, 12, 14]
    assert 'def octet := [' + ','.join(f'table {i}' for i in reps) + ']' in text
    results = []
    for g, mask in records:
        assert len(g) == 26 and valid(tuple(g), 7, 76)
        results.append(fours(g, 24, mask))
    assert Counter(r[2] for r in results) == {26: 7, 27: 8}

    # The blank histograms distinguish representatives. Verify a permutation
    # on every row within each class, even for the original mark mask.
    groups = {i: [] for i in reps}
    for j, (g, mask) in enumerate(records):
        i, = [k for k in reps if results[j][1] == results[k][1]]
        h, target = records[i]
        p = isom(g, h)
        assert p and sorted(p) == list(range(26))
        assert all(image(p, row) == h[p[k]] for k, row in enumerate(g))
        assert image(p, mask) == target
        groups[i].append(j)
    for i in reps:
        report(groups[i], 24, results[i])


if __name__ == '__main__':
    if not __debug__ or sys.argv[1:]:
        raise SystemExit('usage: python3 -IB layouts114.py')
    main()
