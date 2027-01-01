"""Check the edge grouping formula against all five-vertex elimination orders.

Subsets of edges index the subproblems. This computes the minimum and
the number of candidates without materializing the Lean enumeration.
Each vertex elimination fills a clique on its remaining neighbors.
"""

from collections import Counter
from functools import cache
from itertools import combinations, permutations
from math import comb, factorial


def shapes(edges):
    """Return minimum width and total number of ordered, oriented shapes."""
    pairs = [(1 << u) | (1 << v) for u, v in edges]
    full = (1 << len(edges)) - 1
    incident = [0]
    for part in range(1, full + 1):
        bit = part & -part
        incident.append(incident[part ^ bit] | pairs[bit.bit_length() - 1])

    @cache
    def split(part):
        if not part:
            return 0, 1
        if not part & (part - 1):
            return 1, 2
        external = incident[full ^ part] & incident[part]
        # The one-bag decomposition is an upper bound.
        best = incident[part].bit_count() - 1
        count = 0
        left = (part - 1) & part
        while left:
            right = part ^ left
            bag = external | (incident[left] & incident[right])
            lw, ln = split(left)
            rw, rn = split(right)
            best = min(best, max(lw, rw, bag.bit_count() - 1))
            count += ln * rn
            left = (left - 1) & part
        return best, count

    return split(full)


def eliminate(edges, order):
    neighbors = {v: set() for v in order}
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    width = 0
    for v in order:
        live = neighbors.pop(v)
        width = max(width, len(live))
        for u in live:
            neighbors[u].remove(v)
            neighbors[u].update(live - {u})
    return width


def audit(n):
    pairs = list(combinations(range(n), 2))
    orders = list(permutations(range(n)))
    counts = Counter()
    for mask in range(1 << len(pairs)):
        edges = [e for i, e in enumerate(pairs) if mask & (1 << i)]
        width, visits = shapes(edges)
        m = len(edges)
        j = max(m - 1, 0)
        catalan = comb(2*j, j) // (j+1)
        expected = factorial(m) * 2**m * catalan
        optimum = min(eliminate(edges, order) for order in orders)
        if (width, visits) != (optimum, expected):
            raise AssertionError((edges, width, visits, optimum, expected))
        counts[width] += 1
    print(f"PASS {counts.total()} graphs, {len(orders)} orders each, widths and shape counts")
    print("Graphs by width", sorted(counts.items()))


if __name__ == "__main__":
    audit(5)
