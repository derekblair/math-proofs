"""Independent labeled census from the four deficit types in Lean.

Compare the surviving charts with the expansion of Catalog using only
permutations of zeros, packet permutations and even sets of grid flips.
The computations in this file are external to the Lean proof.
"""

import re
import sys
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path

from numbered import EDGES, ENDPOINTS, NINE, STARS, THREE, catalog, grids

ORDERS = tuple(permutations(THREE))
CODES = [33825, 524322, 525314, 8388673, 8389696, 134219777, 2281703456]
GROUP = {sum(c): tuple(tuple(x // 32**p % 32 for p in THREE) for x in c)
         for c in combinations_with_replacement(CODES, 3)}
assert len(GROUP) == 84


def types(src):
    data = (src / "FourTypes.lean").read_text().split("def remaining : List TypeCode := [")[1]
    codes = re.findall(r"\((\d+),(\d+),(\d+)\)", data.split("]")[0])
    assert len(codes) == 4
    for code in codes:
        yield sum((GROUP[int(s)] for s in code), ())


def partitions(labels):
    """Remaining degree capacities sum to the number of unplaced incidences."""
    left = [[3 - d for d in row] for row in labels]
    allowed = [[p for p in THREE if all(1 <= labels[x][q] + labels[y][q] <= 3
                                       for q in THREE if p != q)] for x, y in EDGES]
    packets = [0, 0, 0]

    def distribute(todo):
        if not todo:
            yield tuple(packets)
            return
        best = 4
        for edge in todo:
            x, y = EDGES[edge]
            options = [p for p in allowed[edge] if left[x][p] and left[y][p]]
            if not options:
                return
            if len(options) < best:
                target, choices, best = edge, options, len(options)
        x, y = EDGES[target]
        later = [e for e in todo if e != target]
        for p in choices:
            left[x][p] -= 1
            left[y][p] -= 1
            packets[p] |= 1 << target
            yield from distribute(later)
            packets[p] ^= 1 << target
            left[x][p] += 1
            left[y][p] += 1

    yield from distribute(list(range(27)))


@cache
def colorable(grid, demand):
    """First choose the two color families. A graph of maximum degree
    two splits into two matchings exactly when it is bipartite."""
    links = [(i, j) for i, j in combinations(NINE, 2)
             if i // 3 != j // 3 and i % 3 != j % 3
             and not ENDPOINTS[grid[i]] & ENDPOINTS[grid[j]]]
    need = list(demand)
    deg = [sum(i in e for e in links) for i in NINE]
    assert all(0 <= d <= n <= d + 2 and d <= 2 for d, n in zip(need, deg))
    chosen = [[], []]

    def bipartite(edges):
        sides = {}
        for root in NINE:
            if root in sides:
                continue
            sides[root] = 0
            todo = [root]
            while todo:
                i = todo.pop()
                for x, y in edges:
                    if i != x and i != y:
                        continue
                    j = x ^ y ^ i
                    if j in sides:
                        if sides[i] == sides[j]:
                            return False
                    else:
                        sides[j] = 1 - sides[i]
                        todo.append(j)
        return True

    def select(k):
        if k == len(links):
            return all(bipartite(es) for es in chosen)
        i, j = links[k]
        deg[i] -= 1
        deg[j] -= 1
        for side in (0, 1):
            if 0 <= need[i] - side <= deg[i] and 0 <= need[j] - side <= deg[j]:
                need[i] -= side
                need[j] -= side
                chosen[side].append((i, j))
                if select(k + 1):
                    return True
                chosen[side].pop()
                need[i] += side
                need[j] += side
        deg[i] += 1
        deg[j] += 1
        return False

    return select(0)


def census(labels):
    @cache
    def feasible(p, packet):
        q = (p + 1) % 3
        return [g for g in grids(packet)
                if colorable(g, tuple(3 - sum(labels[x][q] for x in EDGES[e]) for e in g))]

    total = admitted = 0
    charts = set()
    for packets in partitions(labels):
        total += 1
        options = [feasible(p, packet) for p, packet in enumerate(packets)]
        if all(options):
            admitted += 1
            charts.update(product(*options))
    feasible.cache_clear()
    return total, admitted, charts


def normalize(grid):
    """Move the corner and sort both of its neighboring pairs."""
    r, c = divmod(grid.index(min(grid)), 3)
    rows = [r] + sorted(set(THREE) - {r}, key=lambda i: grid[3*i+c])
    cols = [c] + sorted(set(THREE) - {c}, key=lambda j: grid[3*r+j])
    return tuple(grid[3*i+j] for i in rows for j in cols)


@cache
def transports(start, finish):
    """Map the new packet positions to the old, and old zeros to new ones."""
    result = []
    for order in ORDERS:
        rows = [tuple(r[i] for i in order) for r in start]
        for groups in ORDERS:
            choices = [[tuple(3*b+i for i in perm) for perm in ORDERS
                        if all(rows[3*a+j] == finish[3*b+perm[j]] for j in THREE)]
                       for a, b in enumerate(groups)]
            for parts in product(*choices):
                f = sum(parts, ())
                edges = [EDGES.index(tuple(sorted((f[x], f[y])))) for x, y in EDGES]
                result.append((order, edges))
    return result


def expanded(src, labels):
    seen = {}
    for n, (board, _) in enumerate(catalog(src)):
        start = tuple(tuple(3 - sum(x in EDGES[e] for e in g) for g in board) for x in NINE)
        for order, f in transports(start, labels):
            grids0 = []
            for p in order:
                g = tuple(f[e] for e in board[p])
                grids0.append((normalize(g), normalize(tuple(g[3*j+i] for i in THREE for j in THREE))))
            for star in STARS:
                t = tuple(grids0[i][star[i]] for i in THREE)
                assert seen.setdefault(t, n) == n
    return seen


def check(src):
    indexes = set()
    for i, labels in enumerate(types(src)):
        expected = expanded(src, labels)
        total, accepted, charts = census(labels)
        reps = set(expected.values())
        print(i, total, accepted, len(charts), len(expected), len(reps), flush=True)
        assert charts == set(expected)
        assert not indexes.intersection(reps)
        indexes.update(reps)
    assert indexes == set(range(322))


if __name__ == "__main__":
    check(Path(sys.argv[1]))
