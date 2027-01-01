"""At 131 edges, no more than two sixes without a floor at six.

Assume minimum degree six, independence cap eight, triangle freedom and
the deletion floors 76 and 69 at seven and eight. Write T for the b sixes
and 10 - 2b sevens. A seven must see T. An eight with u sixes and v sevens
as neighbors needs 2u+v >= 2. The sum of these loads on all 34 vertices,
including the loads on T itself, is 70-2b.

For a six s, count an eight in N(s) as bad if it sees any other member of T.
The total number of bad incidences, counted at the sixes, is bounded by
the total load above two on eights. Indeed an eight with u+v >= 2 pays
2u+v-2 >= u. Remove the internal cost of T first, with prices 4,3,2 on
edges of types 66,67,77. This leaves an initial budget 22-4b before costs.

An independent set J in T avoiding s, its neighbors there, and their
neighbors can be adjoined to all six neighbors of s except the bad ones.
Hence s must pay at least |J|-2 bad incidences. Enumerate only graphs
on T. A final argument handles equality and a local example at b=2
records the limit of this test. This is an external check.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement


def alpha(graph, available):
    if not available:
        return 0
    i = available.bit_length() - 1
    rest = available ^ (1 << i)
    return max(alpha(graph, rest), 1 + alpha(graph, rest & ~graph[i]))


def allowed(graph, s):
    forbidden = (1 << s) | graph[s]
    for t, row in enumerate(graph):
        if graph[s] >> t & 1:
            forbidden |= row
    return ((1 << len(graph)) - 1) & ~forbidden


def equality(graph, costs, budget):
    """The only surviving low graph has two disjoint edges on four sevens."""
    assert len(graph) == 7 and graph[:3] == [0, 0, 0]
    assert all(row.bit_count() == 1 for row in graph[3:])
    assert costs == [2, 2, 2] and budget == sum(costs)
    # Every eight pays exactly its bad incidences. A bad eight thus
    # touches just one other low vertex besides the given six.
    for s in range(3):
        targets = [t for t in range(7) if t != s]
        possible = []
        for a, b in combinations_with_replacement(targets, 2):
            # Three low vertices missed by the whole neighborhood
            # would already give nine. Allow repeated targets.
            if alpha(graph, allowed(graph, s) & ~((1 << a) | (1 << b))) <= 2:
                possible.append((a, b))
        assert possible == [tuple(t for t in range(3) if t != s)]
    # Each pair of sixes shares exactly one eight, no three share one.
    # The eights off their neighborhoods meet both seven-pairs since
    # they need at least two sevens and cannot hit adjacent vertices.
    # Split by the endpoint hit in the first pair. Each side is independent.
    off = (34 - len(graph)) - (3 * 6 - 3)
    assert off == 12 and 3 + (off + 1) // 2 > 8


def census(b):
    n = 10 - b
    graph = [0] * n
    edges = [(i, j, 2 + (i < b) + (j < b)) for i, j in combinations(range(n), 2)]
    totals = Counter()

    def visit(start, budget):
        # Increasing edge indices and the common-neighbor test visit
        # each labeled triangle-free graph within budget exactly once.
        if all(graph[b:]):
            totals['low'] += 1
            costs = [max(0, alpha(graph, allowed(graph, s)) - 2) for s in range(b)]
            if sum(costs) <= budget:
                totals['paid'] += 1
                if b >= 3:
                    equality(graph, costs, budget)
        if budget < 2:
            return
        for k in range(start, len(edges)):
            i, j, price = edges[k]
            if price > budget or graph[i] & graph[j]:
                continue
            graph[i] |= 1 << j
            graph[j] |= 1 << i
            visit(k + 1, budget - price)
            graph[i] ^= 1 << j
            graph[j] ^= 1 << i

    visit(0, 22 - 4 * b)
    return totals['low'], totals['paid']


def two_sixes():
    """A local incidence pattern only. Edges among eights are unspecified."""
    pairs = [(2, 3), (4, 5), (6, 7)]
    rows = [{0}, {0}, {1}, {1}]
    rows += [{0, i} for i in range(2, 6)] + [{1, i} for i in range(4, 8)]
    rows += [set(p) for p in combinations(range(2, 8), 2) if p not in pairs]
    rows += [{2, 6}, {3, 7}]
    assert len(rows) == 26
    for row in rows:
        assert all(not set(p) <= row for p in pairs)
        assert len(row) + len(row & {0, 1}) >= 2
    for s in range(8):
        hits = [row for row in rows if s in row]
        assert len(hits) == 6
        # Keep every compatible low subset with the low neighbors of s.
        # Even joining all available high neighbors does not give nine.
        for k in range(9):
            for subset in combinations(range(8), k):
                if s in subset or (s >= 2 and (s ^ 1) not in subset):
                    continue
                if any(i in subset and j in subset for i, j in pairs):
                    continue
                assert k + sum(row.isdisjoint(subset) for row in hits) <= 8


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    # Truncating the loss of a vertex below six to two eliminates
    # all such vertices by parity. See the accompanying argument.
    for u in range(9):
        for v in range(9 - u):
            if 2 * u + v >= 2:
                bad = u if u + v >= 2 else 0
                assert bad <= 2 * u + v - 2
                if bad and bad == 2 * u + v - 2:
                    assert u + v == 2
    for b, expected in [(5, (1, 0)), (4, (31, 0)), (3, (937, 3)), (2, (72438, 9765))]:
        counts = census(b)
        assert counts == expected, (b, counts)
        print('sixes', b, 'low graphs', counts[0], 'after bad incidences', counts[1])
    print('b >= 3 after the matching argument', 0)
    two_sixes()
    print('b = 2 local incidence pattern passes, no graph asserted')
