"""Reconstruct the mark graph from the frozen rows on all labelled inputs.

The block ordering fixes a numbering of the 34 residual vertices. This
checks the incidence identities and the tight-degree price arithmetic,
without constructing residual edges or assuming realizability.
"""
from collections import Counter
from itertools import combinations
import sys


def layouts():
    marks = range(6)
    for edges in combinations(combinations(marks, 2), 8):
        if any(not 2 <= sum(a in e for e in edges) <= 4 for a in marks):
            continue
        labels = [frozenset([a]) for a in marks for _ in range(4)]
        labels.extend(map(frozenset, edges))
        labels.extend([frozenset(), frozenset()])
        assert len(labels) == 34 and sum(map(len, labels)) == 40
        yield edges, labels


def run():
    counts = Counter()
    marks = range(6)
    for edges, labels in layouts():
        counts['layouts'] += 1
        rows = [{i for i, lab in enumerate(labels) if a in lab} for a in marks]
        doubles = {i for i, lab in enumerate(labels) if len(lab) == 2}
        graph = [{b for b in marks if b != a and rows[a] & rows[b]} for a in marks]
        assert {(a, b) for a in marks for b in graph[a] if a < b} == set(edges)
        assert sum(map(len, graph)) == 16
        for a in marks:
            partners = [z for i in rows[a] & doubles for z in labels[i] - {a}]
            assert sorted(partners) == sorted(graph[a])
            assert len(rows[a]) == len(partners) + 4
            if len(rows[a]) != 6 or any(len(rows[b]) == 8 and b not in graph[a] for b in marks):
                continue
            counts['good'] += 1
            if all(len(rows[b]) > 6 for b in partners):
                allowances = [sum(labels[j].isdisjoint(labels[i]) for j in doubles)
                              for i in rows[a] & doubles]
                assert max(allowances) <= 4 and 53 + sum(allowances) <= 61
            for b in marks:
                if a == b:
                    continue
                assert len(rows[a] & rows[b]) == (b in graph[a])
                outside = {i for i, lab in enumerate(labels) if lab.isdisjoint({a, b})}
                n = len(outside) + 4
                counts[n] += 1
                assert n == 28 + int(b in graph[a]) - len(graph[b])
                assert outside == set(range(34)) - (rows[a] | rows[b])
                if n == 27:
                    assert len(outside & doubles) == 5 and len(outside - doubles) == 18
                    assert len({labels[i] for i in outside & doubles}) == 5
                # With tight degrees d=9-|label| on the deleted rows,
                # count the edges left and then add the surviving labels.
                cost = sum(9 - len(labels[i]) for i in rows[a] | rows[b])
                base = 132 - cost + sum(len(labels[i]) for i in outside)
                assert base == 172 - 9*(38 - n)
                assert {25: 67, 26: 77, 27: 84}[n] - base == {25: 12, 26: 13, 27: 11}[n]
    assert counts['layouts'] == 2625 and counts['good'] == 5640
    assert (counts[25], counts[26], counts[27]) == (12720, 14040, 1440)
    assert sum(counts[n] for n in (25, 26, 27)) == 5*counts['good']
    print('row layouts, good sixes, ordered restorations at 25,26,27',
          *(counts[key] for key in ('layouts', 'good', 25, 26, 27)))


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit('usage: python3 -IB linkedgraph110.py')
    run()
