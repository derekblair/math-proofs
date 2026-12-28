"""Check the pocket score identity and the two lists of ordered gaps.

These checks concern the integer budgets before the graph searches in
short_pockets.py. An entry in a list does not assert graph existence.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import re


def edge_counts():
    # A singleton has four copies, a pair has one. Edges may join
    # disjoint labels only. Sum the four triple scores on each edge.
    centers = range(4)
    labels = [frozenset({a}) for a in centers for _ in range(4)]
    labels += [frozenset(pair) for pair in combinations(centers, 2)]
    counts = Counter()
    for u, v in combinations(labels, 2):
        if u & v:
            continue
        copies = sum(a not in u | v for a in centers)
        score = copies * (2 if len(u) == len(v) == 1 else 4)
        pair_edge = int(len(u) == len(v) == 2)
        assert score + 4*pair_edge == 4
        counts[len(u), len(v), copies] += 1
    assert counts == {(1, 1, 2): 96, (1, 2, 1): 48, (2, 2, 0): 3}
    floor = 4*7 + 4*48//4
    assert floor == 76
    print('edge types (label sizes, copies)', sorted(counts.items()))
    return floor


def source_lists():
    path = Path(__file__).resolve().parents[3] / 'lean/MathProofs/Erdos151/RamseyPocketSumOrder.lean'
    text = path.read_text(encoding='utf-8')

    def entries(name):
        block = text.split('def '+name+' :', 1)[1].split('\n\n', 1)[0]
        return [tuple(map(int, t)) for t in re.findall(r'\((\d+),(\d+),(\d+)\)', block)]

    first = entries('through79')
    extra = entries('through80')
    assert 'through79 ++' in text
    return first, first+extra


def budgets(floor):
    regular, special = set(), set()
    for edges, expected in enumerate([0, 1, 3, 8, 17, 15], 75):
        # At 80 edges the six pair vertices are independent.
        allowed = range(1 if edges == 80 else 4)
        cases = [(k, g) for k in allowed for g in combinations_with_replacement(range(9), 4)
                 if sum(g) == 2*(edges-floor-k)]
        assert len(cases) == expected
        for k, g in cases:
            assert 4*g[0] <= sum(g) and max(g) <= sum(g)
            assert g[0] <= (edges-floor-k)//2
        (special if edges == 80 else regular).update(g[:3] for _, g in cases)
        print('edges', edges, 'budgets', len(cases), 'by pair edges', sorted(Counter(k for k, _ in cases).items()))
    for total, triples, listed, count in zip((6, 8), (regular, special), source_lists(), (9, 15), strict=True):
        assert triples == {g for g in combinations_with_replacement(range(5), 3)
                           if sum(g)+g[2] <= total}
        assert set(listed) == triples and len(listed) == len(triples) == count
        print('gap sum at most', total, 'first triples', count)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    budgets(edge_counts())
