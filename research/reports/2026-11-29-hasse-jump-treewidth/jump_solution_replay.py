"""Compare the G1 report checks with independent finite specifications.

The path test uses the existing forward stack reader. The reference
parses backwards and tests connectivity in an undirected tree of row
numbers. For the list test enumerate linear extensions independently.
"""

from collections import Counter
from itertools import permutations, product

from jump_automatic_replay import closure
from jump_decomposition_replay import cases, exact_width, read, record, report_size, write
from jump_probe_cost_replay import probe


def width(tape):
    return max(0, max((len(row) for _, row in tape), default=0) - 1)


def check_at(n, edges, k, tape):
    tree = read(tape)
    if tree is None:
        return False
    assert tuple(write(tree)) == tuple(tape)
    bags = {}

    def visit(node, path):
        row, children = node
        bags[path] = row
        for i, child in enumerate(children):
            visit(child, path + (i,))

    visit(tree, ())
    for row in bags.values():
        if (any(x >= n for x in row) or len(set(row)) != len(row)
                or len(row) > k + 1):
            return False
    for x in range(n):
        paths = [p for p in bags if x in bags[p]]
        if not any(all(q[:len(p)] == p and all(x in bags[q[:i]]
                       for i in range(len(p), len(q) + 1)) for q in paths)
                   for p in paths):
            return False
    return all(any(x in row and y in row for row in bags.values()) for x, y in edges)


def bags_bit(n, edges, k, tape):
    return width(tape) == k and check_at(n, edges, k, tape)


def reference(n, edges, tape):
    """Return the required width or a reason for rejection."""
    neighbors = [set() for _ in tape]
    parents = [None]
    for i in reversed(range(len(tape))):
        if not parents:
            return "leftover"
        parent = parents.pop()
        if parent is not None:
            neighbors[i].add(parent)
            neighbors[parent].add(i)
        if not tape[i][0]:
            parents.extend([i, i])
    if parents:
        return "underflow"
    occurrences = [set() for _ in range(n)]
    for i, (_, row) in enumerate(tape):
        for x in row:
            if x not in range(n):
                return "index"
            if i in occurrences[x]:
                return "duplicate"
            occurrences[x].add(i)
    for nodes in occurrences:
        if not nodes:
            return "missing"
        seen = set()
        todo = [next(iter(nodes))]
        while todo:
            i = todo.pop()
            seen.add(i)
            todo.extend((neighbors[i] & nodes) - seen)
        if seen != nodes:
            return "gap"
    if any(occurrences[x].isdisjoint(occurrences[y]) for x, y in edges):
        return "edge"
    return max(1, *(len(row) for _, row in tape)) - 1


def compare(n, edges, tape, stats):
    bound = reference(n, edges, tape)
    k = width(tape)
    good = isinstance(bound, int)
    assert bags_bit(n, edges, k, tape) == good, (n, edges, tape, bound)
    if not good:
        stats[bound] += 1
        return
    assert k == bound
    stats["accepted"] += 1
    for t in range(n + 2):
        assert check_at(n, edges, t, tape) == (bound <= t)
        assert bags_bit(n, edges, t, tape) == (bound == t)
        stats["width trials"] += 1


def tape_cases():
    stats = Counter()
    for n, edges in [(0, ()), (1, ()), (2, ()), (2, ((0, 1),))]:
        # All tags and rows of length at most two, including the bad index n.
        rows = [row for i in range(3) for row in product(range(n + 1), repeat=i)]
        for length in range(4):
            for tape in product(product([False, True], rows), repeat=length):
                compare(n, edges, tape, stats)
    # Both five-node shapes, with every subset in each bag. A gap may
    # be internal to a branch, invisible to a test of just the endpoints.
    rows = [tuple(x for x in range(3) if mask >> x & 1) for mask in range(8)]
    for tags in [(True, True, True, False, False), (True, True, False, True, False)]:
        for bags in product(rows, repeat=5):
            tape = tuple(zip(tags, bags))
            compare(3, ((0, 1), (1, 2)), tape, stats)
    assert all(stats[k] for k in ("underflow", "leftover", "index", "duplicate",
                                  "missing", "gap", "edge", "accepted"))
    print("tapes", dict(sorted(stats.items())))


def witness_bit(n, order, j, word):
    if any(x >= n for x in word) or len(set(word)) < len(word):
        return False
    if any(x not in word for x in range(n)):
        return False
    if any((y, x) in order for i, x in enumerate(word) for y in word[i+1:]):
        return False
    return j == sum(pair not in order for pair in zip(word, word[1:]))


def inspect_list(rows, j, word):
    """The numerical test has two triangular scans and an adjacent scan."""
    n = len(rows)
    if not all(x < n for x in word):
        return False
    if not all(word[i] != word[k] for k in range(len(word)) for i in range(k)):
        return False
    if not all(any(x == i for x in word) for i in range(n)):
        return False
    if not all(not rows[word[k]][word[i]] for k in range(len(word)) for i in range(k)):
        return False
    bumps = sum(rows[word[i]][word[i+1]] for i in range(len(word)-1))
    return j == max(0, len(word)-1-bumps)


def report_bit(n, edges, t, k, tape):
    graph = set(edges) | {(y, x) for x, y in edges}
    return (bags_bit(n, edges, k, tape) and t <= k <= 5*(t+1) and len(tape) <= 2*n+1
            and probe(n, graph, t)[0] and not any(probe(n, graph, i)[0] for i in range(t)))


def list_cases():
    stats = Counter()
    for n, edges in cases():
        if n > 5:
            break
        order = closure(n, edges)
        rows = [[(x, y) in order for y in range(n)] for x in range(n)]
        valid = {}
        for word in permutations(range(n)):
            pos = {x: i for i, x in enumerate(word)}
            if all(pos[x] < pos[y] for x, y in edges):
                valid[word] = max(n-1, 0) - sum(pos[x]+1 == pos[y] for x, y in edges)
        best = min(valid.values())
        graph = set(edges) | {(y, x) for x, y in edges}
        tape = record(n, graph, 1)
        k = width(tape)
        assert report_bit(n, edges, 0, k, tape)
        assert not report_bit(n, edges, 1, k, tape)
        assert not report_bit(n, edges, 0, k+1, tape)
        stats["orders"] += 1
        stats["ties"] += sum(j == best for j in valid.values()) > 1
        # Through four vertices include wrong lengths and out-of-range indices.
        words = (word for i in range(n+2) for word in product(range(n+1), repeat=i))
        for word in words if n <= 4 else permutations(range(n)):
            for j in range(n+1):
                ok = witness_bit(n, order, j, word)
                assert ok == inspect_list(rows, j, word) == (valid.get(word) == j)
                stats["list trials"] += 1
                if ok:
                    assert best <= j
                    stats["optimal" if j == best else "suboptimal"] += 1
                    size = 1 + (j+1) + (1 + sum(x+2 for x in word))
                    total = 1 + size + report_size(0, k, tape)
                    bound = (2*n+1)*(n*n+n+4) + n*n + 6*n + 10
                    assert total <= bound
                    stats["tight size"] += total == bound
    assert stats["suboptimal"] and stats["ties"] and stats["tight size"]
    print("lists", dict(sorted(stats.items())))


def interval_cases():
    data = [(7, tuple((i, i+1) for i in range(6))),
            (7, tuple(product(range(3), range(3, 7)))),
            (9, tuple(product(range(3), range(5, 9)))),
            (12, tuple(product(range(6), range(6, 12))))]
    widths = []
    for n, edges in data:
        graph = set(edges) | {(y, x) for x, y in edges}
        t = next(i for i in range(n+1) if probe(n, graph, i)[0])
        tape = record(n, graph, t+1)
        k, w = width(tape), exact_width(n, graph)
        assert reference(n, edges, tape) == k
        assert t <= w <= k and report_bit(n, edges, t, k, tape)
        for i in range(k+1):
            assert report_bit(n, edges, i, k, tape) == (i == t)
        widths.append((t, w, k))
    assert widths[0] == (0, 1, 4) and max(t for t, _, _ in widths) >= 2
    # This edge is covered only at the root, unlike the producer's leaf routing.
    assert report_bit(2, ((0, 1),), 0, 1, [(True, (0,)), (True, (1,)), (False, (1, 0))])
    print("first guess, exact width, reported width", widths)


if __name__ == "__main__":
    tape_cases()
    list_cases()
    interval_cases()
