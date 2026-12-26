"""Check the four-clique reduction on seven vertices with a fixed four-clique.

The edge condition is tested against maximal cliques, then the reduction
is run on the same vertex set. Every graph on at most seven vertices
containing a four-clique can be put in this family by padding with isolates
and relabeling. The deletion order is deterministic.
"""
from itertools import combinations

V = frozenset(range(7))
Q = frozenset(range(4))
PAIRS = list(combinations(sorted(V), 2))
FOURS = [frozenset(q) for q in combinations(sorted(V), 4)]


def pairs(s):
    return combinations(sorted(s), 2)


def maximal_cliques(adj):
    # Start from edges so that isolates are irrelevant.
    todo = {frozenset((x, y)) for x, y in PAIRS if y in adj[x]}
    result = set()
    while todo:
        nxt = set()
        for c in todo:
            extensions = V.intersection(*(adj[x] for x in c))
            if not extensions:
                result.add(c)
            nxt.update(c | {z} for z in extensions)
        todo = nxt
    return result


def complete(adj, s):
    return all(y in adj[x] for x, y in pairs(s))


def live_degree(adj, x):
    return sum(bool(adj[x] & adj[y]) for y in adj[x])


def check(adj):
    cliques = maximal_cliques(adj)
    choices = {}
    private = True
    for q in FOURS:
        if not complete(adj, q):
            continue
        good = []
        unique = False
        for x, y in pairs(q):
            local = all(q-{w} <= adj[w] for w in adj[x] & adj[y])
            through = [c for c in cliques if x in c and y in c]
            assert through and local == all(q <= c for c in through)
            unique |= len(through) == 1
            if local:
                good.append((x, y))
        if any(live_degree(adj, x) <= 4 for x in q):
            assert good
        if not good:
            return None
        private &= unique
        choices[q] = good[0]

    current = [s.copy() for s in adj]
    steps = 0
    for q, (x, y) in choices.items():
        if complete(current, q):
            current[x].remove(y)
            current[y].remove(x)
            steps += 1
            for c in cliques:
                if len(c) == 2:
                    u, v = sorted(c)
                    assert v in current[u] and not (current[u] & current[v])
                else:
                    assert any(complete(current, t) for t in combinations(c, 3))
    assert not any(complete(current, q) for q in FOURS)
    return private, steps


def main():
    # K6 minus an edge, padded with an isolate. The shared four-clique
    # has no edge private to one maximal clique.
    overlap = [set(range(6)) - {x} for x in range(6)] + [set()]
    overlap[4].remove(5)
    overlap[5].remove(4)
    assert check(overlap)[0] is False
    # Three independent outsiders, each missing a different vertex of Q.
    # Live degree five in every four-clique no longer suffices.
    limit = [set(Q) - {x} for x in Q] + [set(Q) - {x} for x in range(3)]
    for y in range(4, 7):
        for x in limit[y]:
            limit[x].add(y)
    assert all(min(live_degree(limit, x) for x in q) <= 5
               for q in FOURS if complete(limit, q))
    assert check(limit) is None
    rest = [(x, y) for x, y in PAIRS if not {x, y} <= Q]
    passed = private = steps = 0
    for mask in range(1 << len(rest)):
        adj = [set() for _ in V]
        for x, y in list(pairs(Q)) + [e for i, e in enumerate(rest) if mask >> i & 1]:
            adj[x].add(y)
            adj[y].add(x)
        answer = check(adj)
        if answer is not None:
            passed += 1
            private += answer[0]
            steps += answer[1]
    print("inputs, passing, private edge in every four-clique, deletions")
    print(1 << len(rest), passed, private, steps)
    assert (1 << len(rest), passed, private, steps) == (32768, 31316, 29647, 76980)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("checks require assertions")
    main()
