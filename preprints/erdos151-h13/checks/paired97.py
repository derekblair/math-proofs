"""Paired deletions in the degree-five and degree-six case at order 25.

Run weights97.py separately to verify the price certificates. This check
takes their complement in the 19/38 family. It assumes the earlier 19/37
exclusion, the order-19 floor and coverage, triangle freedom and cap seven.

At 64 edges there are three sixes and 22 fives. A five sees at most one
six, since otherwise deleting its closed neighborhood leaves at most 37
edges. Some five x sees a six, so its cut has 38 edges. (At 63 edges the
unique six has a five neighbor giving the forbidden 37 directly.)

Every such first cut must be one of the thirteen tables checked below.
Each has minimum degree two. Every two y has two neighbors A,B whose
degrees sum to six in this table. In the full graph x and y share all
but two of y's neighbors. If y had degree six, at most one neighbor of x
would be exclusive to x. Then A,B would each retain at least four edges,
since neither can see a shared neighbor by triangle freedom.

Thus y has degree five. Its neighbors A,B outside the shared triple can
only lose edges to the two exclusive neighbors U,V of x. Both must have
full degree five, retain three edges each and see both U and V. If the
six adjacent to x is U or V, restart with A,B as the first and second
vertices. They are nonadjacent fives sharing y,U,V, including that six.
The first cut at A again lies among the thirteen, and B has degree at
most two there, hence exactly two. Consequently it suffices to test a
pair x,y sharing a six, with all four edges between {A,B} and {U,V}.
"""
from itertools import combinations_with_replacement
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from budget_rows import load

# Table index, number of possible opposite unions L, pairs of three-rows.
EXPECTED = [(0, 2, 384), (2, 3, 599), (4, 4, 720), (5, 4, 910),
            (6, 4, 888), (7, 5, 785), (8, 5, 979), (9, 6, 1413),
            (10, 8, 2136)]


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def paired(graph, y, a, b):
    # Q remains after both deletions. K is the union of the rows from
    # A,B into Q. Each row has two entries after the edge to y is lost.
    core = [i for i in range(19) if i not in (y, a, b)]

    def restrict(mask):
        return sum(1 << j for j, i in enumerate(core) if mask >> i & 1)

    g = [restrict(graph[i]) for i in core]
    k = restrict(graph[a] | graph[b])
    assert len(g) == 16 and sum(m.bit_count() for m in g) == 64
    full = (1 << 16) - 1
    # Exact independence numbers by omitting or including the first vertex.
    alpha = [0] * (full + 1)
    rows = [[] for _ in range(6)]
    for mask in range(1, full + 1):
        rest = mask & (mask - 1)
        i = (mask ^ rest).bit_length() - 1
        alpha[mask] = max(alpha[rest], 1 + alpha[rest & ~g[i]])
        assert alpha[mask] <= 5
        if alpha[mask] == mask.bit_count():
            rows[alpha[mask]].append(mask)
    # U,V also have degree five, so their union L has at most four
    # entries. K and L are disjoint by the four cross edges. With A,B,x
    # or U,V,y we can use no independent five missing the respective union.
    assert k.bit_count() <= 4 and alpha[full ^ k] <= 4
    unions = pairs = 0
    for other in range(full + 1):
        if other & k or other.bit_count() > 4 or alpha[full ^ other] > 4:
            continue
        unions += 1
        # The three shared neighbors have independent rows of sizes
        # 3,3,4 in Q. Any two of them together with A,B (or U,V) form
        # an independent four. No independent four in Q can miss all
        # their rows. Compare all three pairs, allowing repeated rows.
        left, right = full ^ k, full ^ other
        ok = bytearray(alpha[left & ~s] <= 3 and alpha[right & ~s] <= 3
                       for s in range(full + 1))
        for r, s in combinations_with_replacement(rows[3], 2):
            if ok[r | s]:
                pairs += 1
                assert not any(ok[r | t] and ok[s | t] for t in rows[4])
    return unions, pairs


def main():
    tables = load(19, 38)
    records = json.loads((HERE / 'weights97.json').read_text())
    priced = [i for degree, i, *_ in records if degree == 5]
    assert len(priced) == len(set(priced)) == 404
    assert set(priced) <= set(range(len(tables)))
    discarded, counts = [], []
    for index in sorted(set(range(len(tables))) - set(priced)):
        graph = tables[f'mask19_38_{index}']
        degrees = [m.bit_count() for m in graph]
        assert min(degrees) == 2 and max(degrees) <= 6
        for i, mask in enumerate(graph):
            assert 0 <= mask < 1 << 19 and not mask >> i & 1
            for j in vertices(mask):
                assert graph[j] >> i & 1 and not mask & graph[j]
        for y, degree in enumerate(degrees):
            if degree != 2:
                continue
            a, b = vertices(graph[y])
            assert degrees[a] + degrees[b] == 6
            if min(degrees[a], degrees[b]) < 3:
                discarded.append(index)
            else:
                counts.append((index, *paired(graph, y, a, b)))
    assert discarded == [19, 19, 42, 42, 43, 43, 44, 44]
    assert counts == EXPECTED
    print('Excluded by the two degrees', sorted(set(discarded)))
    print('Table, possible opposite unions, pairs of three-rows')
    for row in counts:
        print(*row)
    print('Totals', sum(u for _, u, _ in counts), sum(p for _, _, p in counts),
          'compatible triples', 0)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('run with assertions enabled')
    main()
