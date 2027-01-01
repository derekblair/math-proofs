"""Check the arithmetic at five blanks, 22 singleton labels, 36 incidences.

Enumerate marked pairs, blank contact counts and lower bounds on the
edges between private groups. The graph inequalities are Lean lemmas.
"""
from itertools import combinations, product

G = (3, 3, 4, 4, 4, 4)
MARKS = range(6)
PAIRS = tuple(combinations(MARKS, 2))


def patterns():
    # A duplicate at a group of four gives an independent six with
    # only two marks. Three copies at a group of three do the same.
    for k in range(3):
        for others in combinations(PAIRS[1:], 7 - k):
            pairs = (PAIRS[0],) * k + others
            if all(G[i] + sum(i in p for p in pairs) == 6 for i in MARKS):
                yield pairs


def budgets(n, spare):
    if n == 0:
        yield ()
    else:
        for i in range(spare + 1):
            for rest in budgets(n - 1, spare - i):
                yield (i,) + rest


def contacts(pairs):
    # x >= 4, costs at least 3,3,6,6,6,6. Six units remain.
    for x in range(4, 11, 2):
        for h in budgets(7, 10 - x):
            if pairs.count((0, 1)) == 2 and h[0] + h[1] < 3:
                continue
            demand = [max(0, 2 - sum(d for p, d in zip(pairs, h) if i in p))
                      for i in (0, 1)]
            if pairs.count((0, 1)) < 2:
                # With only three private contacts, the two missed
                # blanks are adjacent and need distinct row neighbors.
                for i in (0, 1):
                    if sum(d > 0 for p, d in zip(pairs, h) if i in p) < 2:
                        demand[i] = max(1, demand[i])
            for c in budgets(6, 10 - x - sum(h) - sum(demand)):
                cost = tuple(j + b for j, b in zip(c, (3 + demand[0], 3 + demand[1], 6, 6, 6, 6)))
                yield x, cost, h


def feasible(pairs, x, c, hits):
    edges = {(i, j): G[i] + G[j] - 5 for i, j in PAIRS}
    for (i, j), h in zip(pairs, hits):
        size = 5 + G[i] + G[j]
        if h == 0:
            if x + c[i] + c[j] < 5 * (size - 9):
                return False
            need = {11: 15, 12: 20, 13: 26}[size]
            edges[i, j] = max(edges[i, j], need - x // 2 - c[i] - c[j])
        if G[j] == 4:
            edges[i, j] = max(edges[i, j], 2 * (5 + G[i]) - 4 - c[j] - h)
    for i in (0, 1):
        # Reserve each of the five other rows in turn.
        for j in MARKS:
            if i != j:
                used = c[i] + G[i] + sum(e for p, e in edges.items() if i in p and j not in p)
                if used > 8 * G[i]:
                    return False
    return True


def main():
    total = tested = 0
    for pairs in patterns():
        total += 1
        for x, c, h in contacts(pairs):
            tested += 1
            if feasible(pairs, x, c, h):
                raise AssertionError((pairs, x, c, h))
    assert total and tested
    print(total, "pair patterns,", tested, "budgets, none feasible")
    excluded = {(4, 24, 36), (5, 22, 36)}
    rows = [(t, p, s) for t, p, s in product(range(2, 7), range(25), range(36, 41))
            if t + p >= 26 and s + t <= 42 and s + p + 2 * t >= 68
            and (t, p, s) not in excluded and (t != 5 or p <= 22) and (t != 6 or p <= 20)]
    assert len(rows) == 12
    print(rows)


if __name__ == "__main__":
    main()
