"""Check the projection, its additive error and the four triangle bags per arc."""

from collections import Counter
from graphlib import CycleError, TopologicalSorter
from itertools import combinations, permutations, product

from jump_c6_code_replay import matrix


def check_bits():
    matchings = 0
    for bits in product(range(2), repeat=6):
        adjacent = list(zip(bits, bits[1:] + bits[:1]))
        if any(x and y for x, y in adjacent):
            continue
        matchings += 1
        alternating = all(x != y for x, y in adjacent)
        assert (sum(bits) == 3) == alternating
        assert alternating or sum(bits) <= 2
    assert matchings == 18


def source_bags(n, arcs, order):
    """Eliminate in the given order, filling the later neighbours into a clique."""
    adj = [set() for _ in range(n)]
    for u, v in arcs:
        adj[u].add(v)
        adj[v].add(u)
    bags, parent = [], []
    for v in order:
        later = adj[v]
        bags.append(later | {v})
        parent.append(min((order.index(u) for u in later), default=None))
        for u in later:
            adj[u].remove(v)
            adj[u].update(later - {u})
    return max((len(b) - 1 for b in bags), default=0), bags, parent


def check_bags(n, arcs, rows):
    width, base, parent = min(
        (source_bags(n, arcs, order) for order in permutations(range(n))),
        key=lambda result: result[0],
    )
    bags = [{2 * v + bit for v in bag for bit in (0, 1)} for bag in base]
    for k, (u, v) in enumerate(arcs):
        left, last = 2 * u, 2 * v + 1
        anchor = next(i for i, bag in enumerate(base) if {u, v} <= bag)
        a = 2 * n + 4 * k
        for fresh in (a + 2, a + 3, a, a + 1):
            assert {left, last} <= bags[anchor]
            parent.append(anchor)
            anchor = len(bags)
            bags.append({left, last, fresh})
            last = fresh
    assert len(bags) == n + 4 * len(arcs)
    assert all(len(bag) <= 2 * width + 2 for bag in bags)
    for i, p in enumerate(parent):
        assert p is None or (i < p < n if i < n else p < i)
    for v, row in enumerate(rows):
        occurs = {i for i, bag in enumerate(bags) if v in bag}
        assert sum(parent[i] not in occurs for i in occurs) == 1
        for w, edge in enumerate(row):
            if edge:
                assert any(w in bags[i] for i in occurs)
    return width


def induced_dags(n, arcs):
    """Solve the source separately, with no reference to the target order."""
    for mask in range(1 << n):
        graph = TopologicalSorter()
        for u, v in arcs:
            if mask >> u & mask >> v & 1:
                graph.add(v, u)
        try:
            graph.prepare()
        except CycleError:
            continue
        yield mask


def cost_by_mask(n, rows):
    """Track both jump extrema per mask by extending ideals. Keep one best witness."""
    vertices = range(len(rows))
    pred = [sum(1 << i for i in vertices if rows[i][v]) for v in vertices]
    layer = {(0, None, 0): (0, (), 0)}
    for _ in vertices:
        following = {}
        for (used, last, mask), (cost, order, worst) in layer.items():
            for v in vertices:
                if used >> v & 1 or pred[v] & ~used:
                    continue
                bit = 1 << (v // 2) if v < 2*n and v % 2 and last == v-1 else 0
                key = (used | (1 << v), v, mask | bit)
                jump = last is not None and not rows[last][v]
                value = cost + jump
                high = worst + jump
                if key in following:
                    low, witness, previous_high = following[key]
                    high = max(high, previous_high)
                    if low <= value:
                        following[key] = low, witness, high
                        continue
                following[key] = value, order + (v,), high
        layer = following
    result = {}
    for (_, _, mask), (low, witness, high) in layer.items():
        if mask in result:
            prev, order, worst = result[mask]
            low, witness = min((low, witness), (prev, order))
            high = max(high, worst)
        result[mask] = low, witness, high
    return result


def check_projection(n, arcs, rows, counts):
    dags = set(induced_dags(n, arcs))
    size = max(mask.bit_count() for mask in dags)
    want = {mask for mask in dags if mask.bit_count() == size}
    by_mask = cost_by_mask(n, rows)
    best = min(cost for cost, _, _ in by_mask.values())
    assert best == max(0, n + 2 * len(arcs) + (n - size) - 1)
    assert {mask for mask, (cost, _, _) in by_mask.items() if cost == best} == want
    counts['orders'] += 1
    counts['multiple'] += len(want) > 1
    counts['optimal_masks'] += len(want)
    for mask, (cost, order, worst) in by_mask.items():
        assert mask in dags
        deleted = [v for v in range(n) if order.index(2*v) + 1 != order.index(2*v+1)]
        assert deleted == [v for v in range(n) if not mask >> v & 1]
        assert 0 <= len(deleted) - (n - size) <= cost - best
        assert cost == sum(not rows[a][b] for a, b in zip(order, order[1:]))
        counts['masks'] += 1
        counts['strict'] += len(deleted) - (n - size) < worst - best


def main():
    check_bits()
    counts, widths = Counter(), Counter()
    for n in range(5):
        pairs = tuple(permutations(range(n), 2))
        for m in range(len(pairs) + 1):
            for arcs in combinations(pairs, m):
                rows = matrix(n, arcs)
                widths[check_bags(n, arcs, rows)] += 1
                counts['triangles'] += 4 * m
                if len(rows) <= 18:
                    check_projection(n, arcs, rows, counts)
    assert counts['multiple'] and counts['strict']
    print("64 patterns, 18 matchings, source widths", dict(widths), dict(counts))


if __name__ == "__main__":
    main()
