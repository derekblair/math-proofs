"""Replay the proposed rank witnesses and bag extension on all digraphs up to order four."""

from graphlib import CycleError, TopologicalSorter
from itertools import combinations, permutations

from jump_has_tw_eth_c6_replay import unweighted_c6_poset


def subsets(values):
    for count in range(len(values) + 1):
        yield from combinations(values, count)


def check_ranks(n, arcs, adj, chosen):
    # Acyclicity is tested independently on the original vertices.
    order = TopologicalSorter()
    for v in chosen:
        order.add(v)
    for u, v in arcs:
        if u in chosen and v in chosen:
            order.add(v, u)
    try:
        ranks = {v: i for i, v in enumerate(order.static_order())}
    except CycleError:
        return 0

    ceiling = 4 * max(ranks.values(), default=0) + 8
    lo = [4 * ranks[v] + 4 if v in chosen else 0 for v in range(n)]
    hi = [lo[v] if v in chosen else ceiling for v in range(n)]
    for u, _ in arcs:
        private = (lo[u] + 1, lo[u] + 2)
        lo.extend(private)
        hi.extend(private)

    selected = set()
    for x, neighbours in enumerate(adj):
        for y in neighbours:
            assert lo[x] <= hi[y]
            if lo[x] == hi[y]:
                selected.add((x, y))
    want = set(chosen) | set(range(n, n + 2 * len(arcs)))
    assert selected == {(v, v) for v in want}
    return 1


def check_bags(n, arcs, adj):
    # Place v in the path from v to its last neighbour to the right.
    last = list(range(n))
    for u, v in arcs:
        first, end = sorted((u, v))
        last[first] = max(last[first], end)
    bags = [{v for v in range(i + 1) if i <= last[v]} for i in range(n)]
    parent = [i - 1 for i in range(n)]
    width = max((len(b) - 1 for b in bags), default=0)
    for i, (u, v) in enumerate(arcs):
        parent.append(max(u, v))
        assert {u, v} <= bags[parent[-1]]
        bags.append({u, v, n + 2 * i, n + 2 * i + 1})

    doubled = [{(x, side) for x in bag for side in (0, 1)} for bag in bags]
    assert all(len(bag) <= max(2 * width + 1, 7) + 1 for bag in doubled)
    for x, neighbours in enumerate(adj):
        for side in (0, 1):
            occurrences = {i for i, bag in enumerate(doubled) if (x, side) in bag}
            assert sum(parent[i] not in occurrences for i in occurrences) == 1
        for y in neighbours:
            assert any({(x, 0), (y, 1)} <= bag for bag in doubled)


if __name__ == "__main__":
    graphs = witnesses = 0
    for n in range(5):
        for arcs in subsets(list(permutations(range(n), 2))):
            adj = unweighted_c6_poset(n, arcs)
            check_bags(n, arcs, adj)
            graphs += 1
            for chosen in subsets(range(n)):
                witnesses += check_ranks(n, arcs, adj, chosen)
    print(f"{graphs} digraphs with bag checks, {witnesses} induced DAG rank witnesses")
