"""Necessary private group contact counts for the two 131-edge searches."""
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from five_load import BITS, MARKS

PAIRS = tuple(combinations(MARKS, 2))
# Minimum edges at cap four, from RamseyEdges.coefficients.
FLOOR = (0, 0, 0, 0, 0, 1, 2, 3, 4, 7, 10, 15, 20, 26)


def private_bounds(t, groups, labels, d, h, c, rows, adj, minima):
    """Lower bound for M_ab - m_ab before counting edges between a
    private group and a larger label. None means already impossible.
    """
    cost = {}
    for a, b in PAIRS:
        ga, gb = groups[a], groups[b]
        need = max(0, ga+gb-5)
        for i, label in enumerate(labels):
            if BITS[label] != (a, b):
                continue
            # Remove the h_i blank neighbors of this double. What
            # remains of D together with the two groups has cap four.
            n = t+ga+gb-h[i]
            assert 0 <= n <= 13
            restored = h[i]*((ga == 4)+(gb == 4))
            if 2*d+c[a]+c[b]-restored < (t-h[i])*(n-9):
                return None
            need = max(need, FLOOR[n]-d-c[a]-c[b]+restored)
            if ga == 4:
                need = max(need, 2*(t+gb)-4-h[i]-c[a])
            if gb == 4:
                need = max(need, 2*(t+ga)-4-h[i]-c[b])
        cross = sum(len(adj[i] & rows[b]) for i in rows[a])
        cost[a, b] = cost[b, a] = need+cross-minima[a, b]
    return cost


def compatible(groups, labels, rows, adj, degrees, d, h, c, minima, surplus):
    """Match the private rows to the required numbers of neighbors in Z.
    All blanks and private vertices have residual degree eight here.
    """
    z = range(len(labels))
    t = 34-len(labels)-sum(groups)
    assert 2*d+sum(c)+sum(h) == 8*t
    assert len(h) == len(degrees) == len(adj) == len(labels)
    required = [degrees[i]-h[i]-len(adj[i]) for i in z]
    if min(required) < 0:
        return False
    weights = [len(BITS[m])-1 for m in labels]
    load = [sum(weights[j] for j in adj[i]) for i in z]
    cost = private_bounds(t, groups, labels, d, h, c, rows, adj, minima)
    if cost is None or max(cost.values()) > surplus:
        return False

    # b_i counts neighbors of i in P_a. If i misses the positive part
    # of a row that it does not belong to, it must meet P_a. Edges in
    # Z have disjoint neighborhoods in P_a. The sum of incident pair
    # surpluses at a is base + sum(w_i b_i).
    def choices(a):
        base = 8*groups[a]-c[a]+sum(degrees[i]-h[i]+load[i] for i in rows[a])
        base -= sum(minima[a, j] for j in MARKS if j != a)
        lower = [int(i not in rows[a] and adj[i].isdisjoint(rows[a])) for i in z]
        upper = [0 if i in rows[a] else min(groups[a], required[i]) for i in z]
        b = []

        def visit(i, r):
            if r > surplus:
                return
            if i == len(z):
                if r >= 0:
                    yield tuple(b), r
                return
            cap = min(upper[i], (surplus-r)//weights[i])
            for j in adj[i]:
                if j < i:
                    cap = min(cap, groups[a]-b[j])
            for n in range(lower[i], cap+1):
                b.append(n)
                yield from visit(i+1, r+n*weights[i])
                b.pop()

        yield from visit(0, base)

    options = [list(choices(a)) for a in MARKS]
    if not all(options):
        return False
    order = sorted(MARKS, key=lambda a: len(options[a]))

    def bounds(fn, start):
        return [sum(fn(b[i] for b, _ in options[a]) for a in order[start:]) for i in z]

    low = [bounds(min, j) for j in range(7)]
    high = [bounds(max, j) for j in range(7)]
    selected = {}

    def visit(j, left, extra):
        if any(not low[j][i] <= left[i] <= high[j][i] for i in z):
            return False
        if j == 6:
            return extra == 0
        a = order[j]
        for b, r in options[a]:
            if r > extra or any(b[i] > left[i] for i in z):
                continue
            # Each pair surplus is bounded by both incident sums.
            if any(cost[a, k]+sum(b[i] for i in rows[k])+sum(prev[i] for i in rows[a])
                   > min(r, other) for k, (prev, other) in selected.items()):
                continue
            selected[a] = b, r
            if visit(j+1, tuple(left[i]-b[i] for i in z), extra-r):
                return True
            del selected[a]
        return False

    return visit(0, required, 2*surplus)


def distributions(minimum, total):
    """All six counts with these lower bounds and sum."""
    if total < sum(minimum):
        return
    for extra in combinations_with_replacement(MARKS, total-sum(minimum)):
        yield tuple(minimum[a]+extra.count(a) for a in MARKS)
