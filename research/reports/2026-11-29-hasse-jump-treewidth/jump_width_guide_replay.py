"""Supply small bags for the exact width profile replay.

A guide is a rooted pair (integer bag mask, tuple of child guides). Only
failure decides anything about the trial budget. A returned guide can be
wider than the budget even when the answer to the width question is yes.
"""

from itertools import combinations

from jump_schedule_search_replay import split


def _freeze(nodes):
    """Build nested tuples from parent-before-child records without recursion."""
    for i in reversed(range(len(nodes))):
        mask, children = nodes[i]
        nodes[i] = mask, tuple(nodes[j] for j in children)
    return nodes[0]


def _greedy(n, arcs, cap):
    adjacent = [set() for _ in range(n)]
    for u, v in arcs:
        adjacent[u].add(v)
    live = set(range(n))
    saved = []
    while live:
        v = min(live, key=lambda u: (len(adjacent[u]), u))
        later = adjacent[v]
        if len(later) + 1 > cap:
            return None
        live.remove(v)
        saved.append((v, later))
        for u in later:
            adjacent[u].update(later)
            adjacent[u].difference_update((v, u))

    # The first vertex of the later clique has all the others in its bag.
    # A component with no later neighbor hangs from an empty common root.
    index = {v: i for i, (v, _) in enumerate(reversed(saved), 1)}
    nodes = [(0, [])]
    for v, later in reversed(saved):
        parent = max((index[u] for u in later), default=0)
        nodes[parent][1].append(index[v])
        nodes.append(((1 << v) | sum(1 << u for u in later), []))
    return _freeze(nodes)


def _terminal(n, arcs, size):
    """The paper's terminal search with size = trial budget + 1."""
    nodes = []
    pending = [(set(range(n)), set(), None)]
    while pending:
        region, boundary, parent = pending.pop()
        here = len(nodes)
        if parent is not None:
            nodes[parent][1].append(here)
        if len(region) <= 5*size + 1:
            bag = region
        else:
            count = 4*size + 1 - len(boundary)
            assert count >= 1
            marks = boundary | set(sorted(region - boundary)[:count])
            result = split(arcs, region, marks, size)
            if result is None:
                return None
            sep, left, right = result
            bag = marks | sep
            for side in (right, left):
                child = side | sep
                pending.append((child, child & bag, here))
        nodes.append((sum(1 << v for v in bag), []))
    return _freeze(nodes)


def guide(n, edges, k):
    """Return a guide with bags of size at most 5(k+1)+1, or certify tw > k."""
    arcs = {(u, v) for i, j in edges for u, v in ((i, j), (j, i)) if i != j}
    tree = _greedy(n, arcs, 5*(k+1) + 1)
    return tree if tree is not None else _terminal(n, arcs, k+1)


def _check(n, edges, k, tree):
    # A vertex enters from above exactly once iff it occurs and is connected.
    seen = largest = count = 0
    todo = [(0, tree)]
    uncovered = {(1 << u) | (1 << v) for u, v in edges}
    while todo:
        parent, (mask, children) = todo.pop()
        assert not (seen & mask & ~parent)
        seen |= mask
        largest = max(largest, mask.bit_count())
        count += 1
        uncovered = {pair for pair in uncovered if pair & ~mask}
        todo.extend((mask, child) for child in children)
    assert seen == (1 << n)-1 and not uncovered
    assert largest <= 5*(k+1)+1 and count <= 2*n+1
    return largest, count


def replay():
    checked = 0
    for n in range(6):
        pairs = tuple(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [p for i, p in enumerate(pairs) if mask >> i & 1]
            for k in range(max(n, 1)):
                _check(n, edges, k, guide(n, edges, k))
                checked += 1
    # K_{3,3} with an extra edge on the first side. Eliminating the other
    # side first attains the degree lower bound of three. Greedy starts at
    # zero instead, filling the last five vertices to a clique.
    edges = [(u, v) for u in (0, 1, 4) for v in (2, 3, 5)] + [(1, 4)]
    assert _check(6, edges, 3, guide(6, edges, 3))[0] == 5
    print(f"{checked} labelled graph/budget guides, one strict width overestimate")

    forks = 0
    for n, k in ((15, 0), (25, 1), (30, 2)):
        edges = [(i, i+1) for i in range(n-1)] if k else []
        if k == 2:
            edges.append((n-1, 0))
        arcs = set(edges) | {(v, u) for u, v in edges}
        tree = _terminal(n, arcs, k+1)
        _, count = _check(n, edges, k, tree)
        assert count > 1 and count % 2 == 1
        forks += count // 2
    for offset in (0, 4):
        n = offset + 7
        edges = tuple(combinations(range(offset, n), 2))
        assert guide(n, edges, 0) is None
    print(f"3 terminal guides with {forks} forks, 2 separator failures after greedy overflow")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for this replay")
    replay()
