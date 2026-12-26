"""Compare the coded six-cycle reduction with matching and literal jump optima."""

from functools import lru_cache
from itertools import combinations, permutations

from jump_has_tw_eth_c6_replay import (
    max_acyclic_matching,
    maximum_acyclic_subset,
    unweighted_c6_poset,
)


def matrix(n, arcs):
    """Evaluate the parity, quotient and list-position tests from SixCycleCode."""
    def through(i, j, k):
        u, v = arcs[k]
        a = n + 2 * k
        b = a + 1
        return ((i == u and j == v) or (i == u and j == a)
                or (i == a and j == b) or (i == b and j == v))

    def cell(i, j):
        if i % 2 or not j % 2:
            return False
        x, y = i // 2, j // 2
        return x == y or any(through(x, y, k) for k in range(len(arcs)))

    size = 2 * (n + 2 * len(arcs))
    return [[cell(i, j) for j in range(size)] for i in range(size)]


def jumps(rows):
    """Minimize jumps directly by extending order ideals with a known last vertex."""
    vertices = range(len(rows))
    pred = [sum(1 << i for i in vertices if rows[i][j]) for j in vertices]

    @lru_cache(None)
    def visit(remaining, last):
        if not remaining:
            return 0
        return min(
            (last is not None and not rows[last][v]) + visit(remaining ^ (1 << v), v)
            for v in vertices if remaining & (1 << v) and not remaining & pred[v]
        )

    value = visit((1 << len(rows)) - 1, None)
    visit.cache_clear()
    return value


def check_code(n, arcs):
    rows = matrix(n, arcs)
    adj = unweighted_c6_poset(n, arcs)
    expected = {(2 * i, 2 * j + 1) for i, xs in enumerate(adj) for j in xs}
    actual = {(i, j) for i, row in enumerate(rows) for j, hit in enumerate(row) if hit}
    assert len(rows) == 2 * n + 4 * len(arcs)
    assert actual == expected and len(actual) == n + 6 * len(arcs)
    assert not {i for i, _ in actual} & {j for _, j in actual}
    return rows, adj


def main():
    graphs = matrices = ideals = matchings = 0
    for n in range(5):
        pairs = tuple(permutations(range(n), 2))
        for m in range(len(pairs) + 1):
            for arcs in combinations(pairs, m):
                graphs += 1
                rows, adj = check_code(n, arcs)
                matrices += 1
                if m > 1:
                    check_code(n, arcs[::-1])
                    matrices += 1
                if n <= 3 or m <= 2:
                    optimum = max(0, len(rows) - 1 - max_acyclic_matching(adj))
                    matchings += 1
                    offset = max(0, n + 2 * m - 1)
                    dfvs = n - maximum_acyclic_subset(n, arcs)
                    assert optimum == max(0, n + 2 * m + dfvs - 1)
                    assert max(0, optimum - offset) == dfvs
                    if len(rows) <= 18:
                        assert jumps(rows) == optimum
                        ideals += 1
    print(f"{graphs} digraphs, {matrices} matrices, {matchings} decoded matching "
          f"optima, {ideals} direct jump optima")


if __name__ == "__main__":
    main()
