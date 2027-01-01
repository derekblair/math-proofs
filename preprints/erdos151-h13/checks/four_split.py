"""Check the balanced restoration on four-cliques with four small links.

Build the possible live neighborhoods from the six unordered pairs.
Name each outside vertex by its nonempty neighborhood in Q. Private
vertices fill the remaining live slots. Add a lone edge at each center.
"""
from collections import Counter
from itertools import combinations, product

Q = frozenset(range(4))


def pairs(s):
    return combinations(sorted(s), 2)


def attachments():
    # Each pair has exactly one common outsider. No outsider sees all four.
    options = [frozenset(t) for n in (2, 3) for t in combinations(Q, n)]

    def cover(left, chosen):
        if not left:
            missing = [3-sum(x in t for t in chosen) for x in Q]
            assert min(missing) >= 0
            yield chosen+[frozenset([x]) for x in Q for _ in range(missing[x])]
            return
        first = min(left)
        for group in options:
            edges = set(pairs(group))
            if first in edges and edges <= left:
                yield from cover(left-edges, chosen+[group])

    yield from cover(set(pairs(Q)), [])


def adjacencies(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def hosts(groups):
    outside = dict(enumerate(groups, 4))
    live = [{u for u, g in outside.items() if x in g} for x in Q]
    required = set()
    for x in Q:
        assert len(live[x]) == 3
        for y in Q-{x}:
            missed = live[x]-live[y]
            assert len(missed) == 2
            required.add(tuple(sorted(missed)))
    optional = sorted(set(pairs(outside))-required)
    for mask in range(1 << len(optional)):
        old = required | {e for i, e in enumerate(optional) if mask >> i & 1}
        spokes = {(x, u) for x in Q for u in live[x]}
        lone = {(x, len(groups)+4+x) for x in Q}
        yield adjacencies(len(groups)+8, old | spokes | lone | set(pairs(Q))), old, lone


def maximal_at_four(adj):
    # Grow every clique touching Q. Keep only those with no extension.
    seen = set()
    todo = [frozenset([x]) for x in Q]
    while todo:
        s = todo.pop()
        if s in seen:
            continue
        seen.add(s)
        more = set.intersection(*(adj[v] for v in s))
        if not more:
            yield s
        todo.extend(s | {v} for v in more)


def check(adj, old, lone):
    live = [{v for v in adj[x]-Q if adj[v] & adj[x]} for x in Q]
    assert all(len(row) == 3 for row in live)
    maximal = list(maximal_at_four(adj))
    assert all(any(x in s and y in s and not Q <= s for s in maximal) for x, y in pairs(Q))
    tried = 0
    for mate in (1, 2, 3):
        side = {0, mate}
        cross = {(x, y) for x, y in pairs(Q) if (x in side) != (y in side)}
        options = []
        for x in Q:
            far = Q-side if x in side else side
            options.append([u for u in live[x] if not adj[u] & far and live[x]-{u} <= adj[u]])
            assert options[-1]
        for chosen in product(*options):
            selected = lone | cross | set(enumerate(chosen))
            reduced = adjacencies(len(adj), old | selected)
            assert all(v in adj[u] and not reduced[u] & reduced[v] for u, v in selected)
            assert all(any(u in s and v in s for u, v in selected) for s in maximal)
            tried += 1
    return tried


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    patterns, counts, trials = Counter(), Counter(), 0
    for groups in attachments():
        patterns[len(groups)] += 1
        for data in hosts(groups):
            counts[len(groups)] += 1
            trials += check(*data)
    assert patterns == {6: 1, 7: 4} and counts == {6: 8, 7: 16384}
    assert trials == 73752
    print('live outsiders, attachment patterns, graphs')
    for n in sorted(counts):
        print(n, patterns[n], counts[n])
    print('restorations across all balanced splits and spoke choices', trials)
