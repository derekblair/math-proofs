"""Independent arithmetic checks for the endpoint and blank-label restrictions.

All inputs are small integers from the manuscript. This file neither reads
Lean output nor supplies certificates to Lean. No graph census is assumed.
"""

from itertools import combinations, product


def allocations(bounds, budget):
    """Distribute at most the given budget above the lower bounds."""
    if not bounds:
        yield ()
        return
    first, rest = bounds[0], bounds[1:]
    for n in range(first, budget - sum(rest) + 1):
        for tail in allocations(rest, budget - n):
            yield (n,) + tail


def second_cut():
    # A second deletion at degree d leaves 25-d vertices of cap six.
    # In each histogram, spend the available slack on escaping tight cuts.
    floor = {18: 30, 19: 36, 20: 43, 21: 49, 22: 57, 23: 66}
    checks = []
    for counts in allocations((0,) * 5, 26):
        a = counts + (26 - sum(counts),)
        if sum(d * n for d, n in enumerate(a, 2)) != 140:
            continue
        slack = 26 * 70 - sum((floor[25 - d] + d * d) * n for d, n in enumerate(a, 2))
        if slack < 0:
            continue
        assert a[0] == 0
        checks.append(a[3] + a[4] - slack)
    assert min(checks) == 14
    print("Degree histograms", len(checks), "minimum tight second cuts", min(checks))


def orientations():
    possibilities = []
    for edges, total, opposite in product(range(120, 131), (44, 45), (44, 45)):
        other_edges = edges + total - opposite
        assert edges + total + 6 == other_edges + opposite + 6
        if other_edges < 120:
            continue
        if total < opposite:
            assert other_edges < edges
            edges, total, opposite = other_edges, opposite, total
        assert 120 <= edges <= 130 and opposite <= total
        possibilities.append((edges, total, opposite))
    assert len(set(possibilities)) == 33
    print("Oriented short counts", len(set(possibilities)))


def five():
    # Totals for the five large groups, the smaller one and all doubles.
    # For each subset of large partners require the 12-vertex bound and
    # the minimum of three neighbors at each blank in that subgraph.
    maximum = 0
    for costs in allocations((6,) * 5 + (3, 0), 36):
        small, hits = costs[-2:]
        for bits in product((0, 1), repeat=5):
            used = 0
            for c, silent in zip(costs, bits):
                if silent and small + c < 11:
                    break
                used += max(2, 18 - small - c) if silent else 2
            else:
                if used + small <= 24:
                    maximum = max(maximum, hits + sum(bits))
    assert maximum == 3
    print("Five blanks, maximum doubles", maximum)


def six():
    # Small groups come first. An unhit pair (i,j) reserves the row
    # of a third small group w. Among the doubles, any that hit D
    # and avoid w must fit alongside all those costs.
    examined = 0
    g = (3, 3, 3, 4, 4, 4)
    for mass in range(6, 13, 2):
        lower = (5 if mass == 6 else 4,) * 3 + (8,) * 3
        for entry in allocations(lower + (0,), 48 - mass):
            costs, hits = entry[:-1], entry[-1]
            assert hits < 6
            for i, j in combinations(range(6), 2):
                size = 6 + g[i] + g[j]
                if size >= 14 or mass + costs[i] + costs[j] < 6 * (size - 9):
                    continue
                w = next(z for z in range(3) if z not in (i, j))
                spare = 48 - mass - 6 - sum(costs) + costs[w]
                if spare < 0:
                    continue
                examined += 1
                assert g[i] == g[j] == 3 and hits <= 2 and spare == 0
                # At s=36, the only excess above two per nonsingleton is one.
                assert hits + 3 < sum(6 - v for v in g if v == 4)
    assert examined
    print("Six blanks, feasible missed-pair budgets before row count", examined)


def seven():
    g = (3,) * 4 + (4,) * 2
    remaining = []
    for mass in range(12, 17, 2):
        lower = (6 if mass == 12 else 5,) * 4 + (10,) * 2
        for entry in allocations(lower + (0,), 56 - mass):
            costs, hits = entry[:-1], entry[-1]
            for i, j in combinations(range(6), 2):
                size = 7 + g[i] + g[j]
                assert size >= 14 or mass + costs[i] + costs[j] < 7 * (size - 9)
            remaining.append(hits)
    assert max(remaining) == 2
    print("Seven blanks, maximum doubles", max(remaining))


def endpoint():
    rows = []
    for t, p, s in product(range(9), range(25), range(36, 49)):
        if 26 > t + p or s + t > 42 or s + p + 2 * t < 68:
            continue
        if t == 4 and s == 36 or t == 5 and p == 24 or t == 6 and p > 21:
            continue
        if (t, p, s) == (5, 23, 36):
            continue
        rows.append((t, p, s))
    rejected = [(5, 23, 37), (6, 21, 36)]
    assert len(rows) == 15 and set(rejected) <= set(rows)
    print("Remaining triples at 132 edges", [r for r in rows if r not in rejected])


if __name__ == "__main__":
    second_cut()
    orientations()
    five()
    six()
    seven()
    endpoint()
