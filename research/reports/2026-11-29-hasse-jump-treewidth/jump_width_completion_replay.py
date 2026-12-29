"""Recover an optimal bag tape using Boolean width queries on simple graphs.

The oracle searches for a bounded elimination recursively. An independent
permutation scan measures the original width. All tie orders for vertices
occur through five vertices, with separate orders for missing edges.
Neither elimination procedure supplies a witness to the tape generator.
"""

from collections import Counter
from functools import cache
from itertools import combinations, permutations
from random import Random


@cache
def accepts(vertices, edges, k):
    """Try all legal first eliminations, filling the remaining neighbours."""
    if len(vertices) <= k + 1:
        return True
    for v in vertices:
        adjacent = {x for e in edges if v in e for x in e if x != v}
        if len(adjacent) <= k:
            child = frozenset(e for e in edges if v not in e)
            child |= frozenset(combinations(sorted(adjacent), 2))
            if accepts(vertices - {v}, child, k):
                return True
    return False


def exact_width(n, edges):
    """Check every permutation, discarding prefixes that cannot improve."""
    rows = [set() for _ in range(n)]
    for a, b in edges:
        rows[a].add(b)
        rows[b].add(a)
    best = n
    for order in permutations(range(n)):
        graph = [row.copy() for row in rows]
        peak = 0
        for v in order:
            peak = max(peak, len(graph[v]))
            if peak >= best:
                break
            for x in graph[v]:
                graph[x].update(graph[v])
                graph[x].difference_update((x, v))
        else:
            best = peak
    return best


def complete(vertices, edges, missing, oracle):
    calls = 0
    for k in range(len(vertices) + 1):
        calls += 1
        if oracle(vertices, edges, k):
            break
    else:
        raise AssertionError("no feasible width")
    h = edges
    for e in missing:
        calls += 1
        if oracle(vertices, h | {e}, k):
            h = h | {e}
    return k, h, calls


class MissingPivot(Exception):
    """No vertex extends the contact clique."""


def extract(order, edges, h):
    neighbours = [set() for _ in order]
    for x, y in edges:
        neighbours[x].add(y)
        neighbours[y].add(x)
    tape = []

    def visit(s, b):
        row = tuple(sorted(b))
        if s:
            first = next(x for x in order if x in s)
            d, todo = {first}, [first]
            while todo:
                new = (neighbours[todo.pop()] & s) - d
                todo.extend(new)
                d.update(new)
            contacts = b & set().union(*(neighbours[x] for x in d))
            for z in order:
                if z in d and all(e in h for e in combinations(sorted(contacts | {z}), 2)):
                    break
            else:
                raise MissingPivot(d, contacts)
            visit(d - {z}, contacts | {z})
            visit(s - d, b)
        tape.append((not s, row))

    visit(set(order), set())
    return tape


def measure(n, edges, tape):
    """Parse postorder, then test coverage and connectedness in the tree."""
    assert len(tape) == 2*n + 1
    stack, links, bags = [], [], []
    for i, (leaf, row) in enumerate(tape):
        assert tuple(sorted(set(row))) == row
        bags.append(set(row))
        if not leaf:
            assert len(stack) >= 2
            links.extend([(i, stack.pop()), (i, stack.pop())])
        stack.append(i)
    assert stack == [2*n] and not bags[-1]
    assert set().union(*bags) == set(range(n))
    for x, y in edges:
        assert any(x in b and y in b for b in bags)
    for x in range(n):
        # The induced subgraph of a tree is a forest, so the edge count
        # characterizes connectedness for the nonempty set of occurrences.
        count = sum(x in b for b in bags)
        assert sum(x in bags[i] and x in bags[j] for i, j in links) == count - 1
    return max(0, max(map(len, bags)) - 1)


def replay(n, pairs, edges, orders, rng, stats):
    vertices = frozenset(range(n))
    actual = exact_width(n, edges)
    missing = [e for e in pairs if e not in edges]
    completions = set()
    for i, order in enumerate(orders):
        if i == 1:
            missing.reverse()
        elif i > 1:
            rng.shuffle(missing)
        w, h, calls = complete(vertices, edges, missing, accepts)
        assert w == actual and edges <= h
        assert calls == actual + 1 + n*(n-1)//2 - len(edges)
        if h not in completions:
            # These extra checks are outside the search procedure.
            assert len(h) == w*n - w*(w+1)//2
            assert all(not accepts(vertices, h | {e}, w) for e in pairs if e not in h)
            completions.add(h)
        tape = extract(order, edges, h)
        assert measure(n, edges, tape) == actual
        stats["calls"] += calls
        stats["added edges"] += len(h) - len(edges)
        stats["records"] += len(tape)
        stats["tapes"] += 1
    stats["graphs"] += 1
    stats["multiple completions"] += len(completions) > 1


def negative_controls():
    """Leave one chord out of a fan triangulation on each cycle."""
    for n in (4, 5, 6):
        cycle = frozenset((i, i+1) for i in range(n-1)) | {(0, n-1)}
        partial = cycle | {(0, j) for j in range(2, n-2)}
        assert exact_width(n, cycle) == exact_width(n, partial) == 2
        try:
            extract(range(n), cycle, partial)
        except MissingPivot as exc:
            assert exc.args == ({n-2, n-1}, {0, n-3})
        else:
            raise AssertionError("incomplete fan unexpectedly succeeded")
        fixed = extract(range(n), cycle, partial | {(0, n-2)})
        assert measure(n, cycle, fixed) == 2


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for this replay")
    rng = Random(19681)
    small = Counter()
    for n in range(6):
        pairs = tuple(combinations(range(n), 2))
        for m in range(len(pairs) + 1):
            for graph in combinations(pairs, m):
                replay(n, pairs, frozenset(graph), permutations(range(n)), rng, small)
    assert small["graphs"] == 1100 and small["multiple completions"]
    print("all simple graphs through five vertices", dict(small))
    larger = Counter()
    for n in (6, 7, 8):
        pairs = tuple(combinations(range(n), 2))
        for density in range(1, 9):
            edges = frozenset(e for e in pairs if rng.randrange(10) < density)
            orders = [rng.sample(range(n), n) for _ in range(8)]
            replay(n, pairs, edges, orders, rng, larger)
    assert larger["graphs"] == 24 and larger["tapes"] == 192
    print("seeded graphs on six to eight vertices", dict(larger))
    negative_controls()
    print("three incomplete fans rejected and repaired")


if __name__ == "__main__":
    main()
