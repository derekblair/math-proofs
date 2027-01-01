"""Exercise guess selection, residual cuts and the resulting binary bag tree.

The graph is undirected. Check the output decomposition independently by
following parent pointers for each vertex and inspecting all original edges.
"""

from itertools import combinations, product


def cut(network, sources, sinks, k):
    residual = network.copy()
    for _ in range(k + 1):
        reached = set(sources)
        stack = []
        while reached.isdisjoint(sinks):
            for i, (a, b) in enumerate(residual):
                if a in reached and b not in reached:
                    stack.append(residual.pop(i))
                    reached.add(b)
                    break
            else:
                return reached
        # All sources are inputs and all sinks outputs. The last port is
        # therefore the unique newly reached sink.
        end = stack[-1][1]
        while stack:
            a, b = stack.pop()
            if end == b:
                end = a
                residual.insert(0, (b, a))
            else:
                residual.insert(0, (a, b))
        assert end in sources and len(network) == len(residual)
    return set()


def split(edges, region, marks, k):
    vs = sorted(region)
    links = [(2*x+1, 2*y) for x in vs for y in vs if (x, y) in edges]
    network = [(2*x, 2*x+1) for x in vs] + links * (k+1)
    W = sorted(marks)
    for pattern in product(range(3), repeat=len(W)):
        if 4 * max(pattern.count(0), pattern.count(1)) > 3 * len(W):
            continue
        sources = {2*x for x, s in zip(W, pattern) if s != 1}
        sinks = {2*x+1 for x, s in zip(W, pattern) if s != 0}
        reached = cut(network, sources, sinks, k)
        deleted = {x for x in vs if 2*x in reached and 2*x+1 not in reached}
        kept = {x for x in vs if 2*x in reached and 2*x+1 in reached}
        other = region - deleted - kept
        if (len(deleted) <= k and 4 * max(len(kept & marks), len(other & marks)) <= 3 * len(W)
                and not any((x, y) in edges for x in kept for y in other)):
            return deleted, kept, other
    return None


def attempt(n, edges, t):
    k = t + 1
    bags, parents = [], []

    def visit(region, boundary, parent, fuel):
        assert len(region - boundary) <= fuel
        assert boundary <= region and len(boundary) <= 4*k
        if len(region) <= 5*k+1:
            parents.append(parent)
            bags.append(region)
            return True
        marks = boundary | set(sorted(region - boundary)[:4*k+1-len(boundary)])
        result = split(edges, region, marks, k)
        if result is None:
            return False
        sep, a, b = result
        root = len(bags)
        bag = marks | sep
        parents.append(parent)
        bags.append(bag)
        left, right = a | sep, b | sep
        assert len(left - bag) + len(right - bag) < len(region - boundary)
        return (visit(left, left & bag, root, fuel-1)
                and visit(right, right & bag, root, fuel-1))

    success = visit(set(range(n)), set(), -1, n)
    assert len(bags) <= 2*n+1
    if success:
        assert len(bags) % 2 == 1 and max(map(len, bags)) <= 5*k+1
        for x in range(n):
            seen = {i for i, bag in enumerate(bags) if x in bag}
            assert sum(parents[i] not in seen for i in seen) == 1
        for x, y in edges:
            assert any(x in bag and y in bag for bag in bags)
    return success, len(bags)


def instances():
    for n in range(12):
        path = [(x, x+1) for x in range(n-1)]
        yield n, [], 0
        yield n, path, int(n >= 2)
        yield n, combinations(range(n), 2), max(n-1, 0)
        if n > 2:
            yield n, path + [(n-1, 0)], 2
    yield 12, [(x, x+1) for x in range(11)], 1
    # First guess can split at the root but fails on the dense child.
    yield 11, combinations(range(4, 11), 2), 6


if __name__ == "__main__":
    cases = rejected = partial = forks = 0
    for n, pairs, width in instances():
        edges = {(x, y) for u, v in pairs for x, y in ((u, v), (v, u))}
        for t in range(n + 1):
            success, count = attempt(n, edges, t)
            if success:
                assert t <= width
                forks += count // 2
                break
            rejected += 1
            partial += int(count > 0)
        else:
            raise AssertionError("no successful guess")
        cases += 1
    assert partial and forks
    print(f"{cases} graphs, {rejected} failed guesses ({partial} below the root), "
          f"{forks} forks in accepted schedules")
