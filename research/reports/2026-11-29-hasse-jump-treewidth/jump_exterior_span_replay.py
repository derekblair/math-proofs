"""Interval guides, first contact and the effect of a permutation.

Read explicit tapes in both modes. An independent small oracle optimizes
over partitions at forks, without any exterior keys or future matrices.
"""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product


def intervals(order):
    # The numerical guide retains repeated prefixes and empty windows.
    n = len(order)
    assert sorted(order) == list(range(n))
    windows = [frozenset(order[:i][::-1][:j]) for i, j in product(range(n+1), repeat=2)]
    assert len(windows) == (n+1)**2
    guide = set(windows)
    assert guide == {frozenset(order[i:j]) for j in range(n+1) for i in range(j+1)}
    return guide


def reading(arcs, directed):
    return arcs if directed else arcs | {(y, x) for x, y in arcs}


def reduced(n, graph):
    return len({tuple(((x, z) in graph, (z, x) in graph) for z in range(n))
                for x in range(n)}) == n


def shortest_edge(order, graph):
    pos = {x: i for i, x in enumerate(order)}
    return min(abs(pos[x]-pos[y])+1 for x, y in graph)


def read(tape, order, k, graph, directed, stats):
    guide, stack, leaves, first = intervals(order), [], [], []
    for op, a, b in tape:
        if op in (0, 1):
            assert 0 <= a < k
            c, edges = {}, set()
            if op == 1:
                leaves.append(b)
                c[b] = a
        elif op == 2:
            r, right = stack.pop()
            l, left = stack.pop()
            assert l.keys().isdisjoint(r)
            c, edges = l | r, left | right
            if (not any(x in l and y in l or x in r and y in r for x, y in graph)
                    and any(x in c and y in c for x, y in graph)):
                # This is a minimal fork whose support contains an edge.
                assert not edges
                if reduced(len(order), graph):
                    assert len(set(c.values())) == len(c) <= k
                first.append(len(c))
        else:
            c, edges = stack.pop()
            assert 0 <= a < k and 0 <= b < k
            if op == 3:
                c = {x: b if i == a else i for x, i in c.items()}
            else:
                assert op == 4 and a != b
                links = {(x, y) for x in c if c[x] == a for y in c if c[y] == b}
                edges |= reading(links, directed)
        assert frozenset(c) in guide and edges <= graph
        stack.append((c, edges))
    assert len(stack) == 1 and stack[0][1] == graph and leaves == order
    assert shortest_edge(order, graph) <= min(first)
    stats['tapes'] += 1
    stats['first contacts'] += len(first)
    stats['instructions'] += len(tape)
    return min(first)


@cache
def partitions(s):
    if not s:
        return ((),)
    x = frozenset([min(s)])
    result = []
    for p in partitions(s-x):
        result.append((x,)+p)
        for j, block in enumerate(p):
            result.append((x | block,)+p[:j]+p[j+1:])
    return result


def optimum(n, graph, guide):
    """At the last fork try all colour partitions before any final merges.

    Any required cross arc must lie in a wholly safe colour rectangle.
    Add these links immediately. A child may use any refinement of the
    required partition and merge each block into its prescribed colour.
    """
    @cache
    def solve(s, required):
        if len(s) <= 1:
            return 1
        best = len(s)
        for p in partitions(s):
            if len(p) >= best or not all(any(b <= r for r in required) for b in p):
                continue
            block = {x: b for b in p for x in b}
            for left in guide:
                if not left < s or min(s) not in left or s-left not in guide:
                    continue
                cross = ((x, y) for x, y in graph if x in s and y in s
                         and (x in left) != (y in left))
                if any((u, v) not in graph for x, y in cross
                       for u in block[x] for v in block[y]):
                    continue
                costs = [solve(a, frozenset(b & a for b in p if b & a))
                         for a in (left, s-left)]
                best = min(best, max(len(p), *costs))
        return best

    # All guides tested here contain a complete binary parse on any
    # nonempty listed support. Distinct leaf colours always suffice.
    full = frozenset(range(n))
    ans = solve(full, frozenset([full]))
    solve.cache_clear()
    return ans


def small(stats):
    for n in range(1, 5):
        names = list(range(n))
        pairs = list(combinations(names, 2))
        full = {frozenset(a) for i in range(n+1) for a in combinations(names, i)}
        for bits in product((False, True), repeat=len(pairs)):
            rel = {a for a, b in zip(pairs, bits) if b}
            if any((x, z) not in rel for x, y in rel for u, z in rel if y == u):
                continue
            covers = rel - {(x, z) for x, y in rel for u, z in rel if y == u}
            for directed in (False, True):
                graph = reading(covers, directed)
                k = optimum(n, graph, full)
                widths = []
                for xs in permutations(names):
                    val = optimum(n, graph, intervals(xs))
                    widths.append(val)
                    if graph and reduced(n, graph):
                        assert val >= shortest_edge(xs, graph)
                        stats['span bounds'] += 1
                    stats['strict increases'] += val > k
                    stats['permutations'] += 1
                assert min(widths) == k
                stats['minimum comparisons'] += 1
    assert stats['strict increases']
    for directed in (False, True):
        graph = reading(set(product((0, 1), (4, 5))), directed)
        order = list(range(6))
        assert not reduced(6, graph)
        assert optimum(6, graph, intervals(order)) == 3 < shortest_edge(order, graph)
        stats['nonreduced counterexamples'] += 1


def matching(m, stats):
    natural = list(range(2*m))
    paired = [x for j in range(m) for x in (j, j+m)]
    separate, sequential = [(0, 0, 0)], [(0, 0, 0)]
    for j in range(m):
        separate += [(1, 0, j), (1, 1, j+m), (2, 0, 0), (4, 0, 1), (2, 0, 0)]
        sequential += [(1, j, j), (2, 0, 0)]
    for j in range(m):
        fresh = m if j == 0 else 0
        sequential += [(1, fresh, j+m), (2, 0, 0), (4, j, fresh), (3, j, m), (3, fresh, m)]
    for directed in (False, True):
        graph = reading({(i, m+i) for i in range(m)}, directed)
        assert reduced(2*m, graph)
        for tape, order, k in ((separate, paired, 2), (sequential, natural, m+1)):
            assert shortest_edge(order, graph) == k
            assert read(tape, order, k, graph, directed, stats) == k
            if m <= 4:
                assert optimum(2*m, graph, intervals(order)) == k
                stats['interval minima'] += 1
    stats['sizes'] += 1
    stats['largest palette'] = max(stats['largest palette'], m+1)


def tail(n, stats):
    order = list(range(n))
    tape = [(1, 2, 0), (1, 0, 1), (2, 0, 0), (4, 2, 0),
            (1, 1, 2), (1, 0, 3), (2, 0, 0), (4, 1, 0),
            (2, 0, 0), (4, 2, 1), (3, 1, 2), (1, 1, 4),
            (2, 0, 0), (4, 0, 1), (3, 2, 0)]
    for x in order[5:]:
        tape += [(1, 2, x), (2, 0, 0), (4, 1, 2), (3, 1, 0), (3, 2, 1)]
    assert len(tape) == 15+5*(n-5)
    arcs = {(0, 1), (0, 2), (1, 4)} | {(x, x+1) for x in range(2, n-1)}
    for directed in (False, True):
        graph = reading(arcs, directed)
        assert reduced(n, graph)
        read(tape, order, 3, graph, directed, stats)
        if n <= 7:
            assert optimum(n, graph, intervals(order)) == 3
            stats['interval minima'] += 1
    stats['sizes'] += 1
    stats['largest order'] = max(stats['largest order'], n)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    data = Counter()
    small(data)
    print('small', dict(sorted(data.items())))
    for trial, sizes in ((matching, (*range(1, 13), 16, 32, 64)),
                         (tail, (*range(5, 17), 32, 64, 128))):
        data = Counter()
        for size in sizes:
            trial(size, data)
        print(trial.__name__, dict(sorted(data.items())))
