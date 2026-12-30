"""Deterministic bounded-width edge shapes from graph records. See SEPARATORS.md."""

from collections import Counter, deque
from itertools import combinations
from typing import NamedTuple


class Construction(NamedTuple):
    # None for no edges, input edge index for a leaf, (left, right) for a fork.
    shape: object
    width: int
    k: int
    labels: tuple
    bags: list            # dense vertex indices into labels
    parents: list


def components(adj, vertices):
    remaining = set(vertices)
    while remaining:
        first = min(remaining)
        remaining.remove(first)
        part = {first}
        queue = [first]
        for v in queue:
            for u in sorted(adj[v] & remaining):
                remaining.remove(u)
                part.add(u)
                queue.append(u)
        yield part


def cut(adj, vertices, left, right, budget):
    """A vertex cut disjoint from both sides, or None if over budget."""
    source = 2 * len(adj)
    sink = source + 1
    residual = [[0] * (sink + 1) for _ in range(sink + 1)]
    high = budget + 1
    for v in vertices:
        i = 2 * v
        residual[i][i + 1] = high if v in left or v in right else 1
        if v in left:
            residual[source][i] = high
        if v in right:
            residual[i + 1][sink] = high
        for u in adj[v] & vertices:
            residual[i + 1][2 * u] = high

    for _ in range(high):
        parent = [-1] * (sink + 1)
        parent[source] = source
        queue = deque([source])
        while queue and parent[sink] < 0:
            v = queue.popleft()
            for u, room in enumerate(residual[v]):
                if room and parent[u] < 0:
                    parent[u] = v
                    queue.append(u)
        if parent[sink] < 0:
            return {v for v in vertices if parent[2*v] >= 0 > parent[2*v + 1]}
        u = sink
        while u != source:
            v = parent[u]
            residual[v][u] -= 1
            residual[u][v] += 1
            u = v
    return None


def separate(adj, vertices, terminals, k):
    """Try all terminal splits up to exchanging the two sides."""
    for z in range(k + 1):
        for deleted in combinations(sorted(terminals), z):
            removed = set(deleted)
            live = sorted(terminals - removed)
            for size in range(len(live) - 2*k, 2*k + 1):
                for rest in combinations(live[1:], size - 1):
                    left = {live[0], *rest}
                    right = set(live) - left
                    if any(adj[v] & right for v in left):
                        continue
                    extra = cut(adj, vertices - removed, left, right, k - z)
                    if extra is not None:
                        return removed | extra
    return None


def attempt(adj, k):
    """Parents precede children. Failure aborts only this guess."""
    bags, parents = [], []
    pending = [(set(range(len(adj))), set(), None)]
    while pending:
        vertices, boundary, parent = pending.pop()
        bag = vertices
        if len(vertices) > 3*k + 1:
            take = 3*k + 1 - len(boundary)
            terminals = boundary | set(sorted(vertices - boundary)[:take])
            separator = separate(adj, vertices, terminals, k)
            if separator is None:
                return None
            bag = terminals | separator
            for part in components(adj, vertices - bag):
                contact = set().union(*(adj[v] & bag for v in part))
                if len(contact) > 3*k:
                    raise AssertionError("boundary overflow")
                pending.append((part | contact, contact, len(bags)))
        bags.append(bag)
        parents.append(parent)
    return bags, parents


def group(edges, bags, parents):
    """Assign each edge to the first covering bag. Collapse empty branches."""
    groups = [None] * len(bags)

    def add(index, piece):
        if piece is not None:
            old = groups[index]
            groups[index] = piece if old is None else (old, piece)

    for i, (u, v) in enumerate(edges):
        add(next(j for j, bag in enumerate(bags) if u in bag and v in bag), i)
    for j in range(len(bags) - 1, 0, -1):
        add(parents[j], groups[j])
    return groups[0]


def measure(edges, shape):
    """Count the vertices meeting at least two regions at each fork."""
    if shape is None and not edges:
        return 0
    degree = Counter(v for e in edges for v in e)
    seen, stack = set(), []
    pending = [shape]
    width = 1
    while pending:
        node = pending.pop()
        if node is None:  # combine two nonempty children
            right, left = stack.pop(), stack.pop()
            total = left + right
            junction = sum(total[v] < degree[v] or (v in left and v in right)
                           for v in total)
            width = max(width, junction - 1)
            stack.append(total)
        elif isinstance(node, int):
            if not 0 <= node < len(edges) or node in seen:
                raise ValueError("bad edge index")
            seen.add(node)
            stack.append(Counter(edges[node]))
        else:
            left, right = node
            if left is None or right is None:
                raise ValueError("empty child")
            pending.extend((None, right, left))
    if stack != [degree] or len(seen) != len(edges):
        raise ValueError("incomplete shape")
    return width


def construct(edges):
    """Edges may have either orientation. No dependence on the label universe."""
    edges = list(edges)
    labels = tuple(sorted({v for e in edges for v in e}))
    if any(not isinstance(v, int) or v < 0 for v in labels):
        raise ValueError("expected nonnegative integer labels")
    rank = {v: i for i, v in enumerate(labels)}
    dense = [(rank[u], rank[v]) for u, v in edges]
    adj = [set() for _ in labels]
    for u, v in dense:
        if u == v or u in adj[v]:
            raise ValueError("expected simple graph records")
        adj[u].add(v)
        adj[v].add(u)
    for k in range(1, max(1, len(adj)) + 1):
        result = attempt(adj, k)
        if result is not None:
            bags, parents = result
            shape = group(dense, bags, parents)
            return Construction(shape, measure(dense, shape), k, labels, bags, parents)
    raise AssertionError("last guess fits a single bag")


def audit():
    from functools import cache
    from random import Random

    from urm_nice import normalize

    @cache
    def optimum(rows):
        """All vertex eliminations, reindexing after each clique fill."""
        best = max(0, len(rows) - 1)
        for v, live in enumerate(rows):
            if live.bit_count() >= best:
                continue
            lower = (1 << v) - 1
            child = []
            for u, neighbors in enumerate(rows):
                if u == v:
                    continue
                if (live >> u) & 1:
                    neighbors |= live ^ (1 << u)
                child.append((neighbors & lower) | ((neighbors >> (v + 1)) << v))
            best = min(best, max(live.bit_count(), optimum(tuple(child))))
        return best

    def brute(adj, vertices, terminals, k):
        """Try all deletions. Use transitive closure to check each proposal."""
        def good(cutset):
            if len(cutset) > k or not cutset <= vertices:
                return False
            reach = {u: (adj[u] | {u}) - cutset for u in vertices - cutset}
            for v in reach:
                for u in reach:
                    if v in reach[u]:
                        reach[u].update(reach[v])
            return all(len(hit & terminals) <= 2*k for hit in reach.values())

        found = separate(adj, vertices, terminals, k)
        exists = any(good(set(choice)) for z in range(k+1)
                     for choice in combinations(sorted(vertices), z))
        if (found is not None) != exists or (exists and not good(found)):
            raise AssertionError((adj, terminals, k, found, exists))
        return int(exists)

    def check(edges, bound, exact=False):
        result = construct(edges)
        n = len(result.labels)
        dense = [tuple(sorted(result.labels.index(v) for v in e)) for e in edges]
        normalize(n, dense, result.bags, result.parents)  # independent bag validator
        if not (len(result.bags) <= max(n, 1) and result.k <= bound + 1
                and max(map(len, result.bags)) <= 4*result.k + 1):
            raise AssertionError((edges, result, bound))

        # Repeat the width calculation top down with actual outside sets.
        def inspect(node, outside):
            if node is None:
                return set(), 0
            if isinstance(node, int):
                return set(edges[node]), 2
            left, right = node
            a, b = support(left), support(right)
            junction = (outside & (a | b)) | (a & b)
            _, x = inspect(left, outside | b)
            _, y = inspect(right, outside | a)
            return a | b, max(len(junction), x, y)

        def support(node):
            if isinstance(node, int):
                return set(edges[node])
            return support(node[0]) | support(node[1])

        labels, room = inspect(result.shape, set())
        if not (labels == set(result.labels) and max(0, room-1) == result.width
                and result.width <= 4*result.k and (not exact or bound <= result.width)):
            raise AssertionError((edges, result, bound))
        return result

    counts = Counter()
    successes = 0
    pairs = list(combinations(range(6), 2))
    for mask in range(1 << len(pairs)):
        edges = [e for i, e in enumerate(pairs) if (mask >> i) & 1]
        adj = [set() for _ in range(6)]
        for u, v in edges:
            adj[u].add(v)
            adj[v].add(u)
        successes += brute(adj, set(range(6)), set(range(4)), 1)
        width = optimum(tuple(sum(1 << v for v in nbrs) for nbrs in adj))
        counts[check(edges, width, exact=True).k] += 1
    print("PASS six vertices, all graphs by first successful guess", sorted(counts.items()))
    print(f"PASS k=1 separator against exhaustive deletion, {successes}/{counts.total()} feasible")

    rng = Random(197)
    successes = 0
    for i in range(512):
        adj = [set() for _ in range(9)]
        for u, v in combinations(range(9), 2):
            if rng.randrange(8) <= i % 7:
                adj[u].add(v)
                adj[v].add(u)
        successes += brute(adj, set(range(9)), set(range(7)), 2)
    print(f"PASS k=2 separator against exhaustive deletion, {successes}/512 feasible")

    # Each new vertex attaches to a clique on at most b previous vertices.
    cases = Counter()
    for b in range(1, 5):
        for _ in range(8):
            labels = [2**(128 + i) + i for i in range(20)]
            rng.shuffle(labels)
            clique = labels[:b]
            edges = list(combinations(clique, 2))
            for u in labels[b:]:
                edges.extend((u, v) for v in clique)
                clique[rng.randrange(b)] = u
            rng.shuffle(edges)
            cases[check(edges, b).k] += 1
    print("PASS sparse labels on 20 vertices by first successful guess", sorted(cases.items()))
    for bad in [[(1, 1)], [(1, 2), (2, 1)], [(-1, 0)]]:
        try:
            construct(bad)
        except ValueError:
            continue
        raise AssertionError(bad)
    print("PASS three malformed record lists rejected")


if __name__ == "__main__":
    audit()
