"""Compare short certificates from rooted forests with exact elimination.

Enumerate all labelled forests for small inputs, including disconnected
ones. For the larger controls use a single specified forest. Enlarge a
minimum-width tape one vertex at a time and test all resulting widths.
This gives no time bound for finding a forest.
"""

from collections import Counter
from itertools import product

from jump_bag_signals_replay import check
from jump_decomposition_replay import cases, exact_width, record
from jump_probe_cost_replay import probe
from jump_solution_replay import report_bit, width


def forest(parent):
    """A root is its own parent. Reject every longer cycle."""
    vertices = range(len(parent))
    above = []
    for x in vertices:
        chain = {x}
        while parent[x] != x:
            x = parent[x]
            if x in chain:
                return None
            chain.add(x)
        above.append(chain)
    below = [{x for x in vertices if y in above[x]} for y in vertices]
    return above, below


def certificate(edges, rooted):
    """Make one fork per vertex, with the current boundary at its root."""
    above, below = rooted
    n = len(above)
    vertices = set(range(n))
    assert all(x in above[y] or y in above[x] for x, y in edges)
    adj = [set() for _ in vertices]
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    bags = [{z} | {y for y in above[z] if not adj[y].isdisjoint(below[z])}
            for z in range(n)]
    measured = max([1] + [len(b) for b in bags]) - 1

    def visit(interior, boundary):
        assert interior.isdisjoint(boundary)
        assert all(below[x] <= interior and adj[x] <= interior | boundary for x in interior)
        assert len(boundary) <= measured + 1
        row = tuple(sorted(boundary))
        if not interior:
            return [(True, row)]
        z = max(interior, key=lambda x: (len(below[x]), -x))
        assert above[z] & interior == {z}
        assert bags[z] - {z} <= boundary
        left = visit(below[z] - {z}, bags[z])
        right = visit(interior - below[z], boundary)
        tape = left + right + [(False, row)]
        assert len(tape) == 2*len(interior) + 1
        return tape

    tape = visit(vertices, set())
    assert len(tape) == 2*n + 1
    assert check(n, edges, tape) == measured
    return measured, tape


def width_range(n, edges, first, actual, tape, stats):
    """Extend one minimizer, preserving every postorder tag and position."""
    tags = [tip for tip, _ in tape]
    assert len(tags) == 2*n + 1
    maximum = max(n-1, 0)
    limit = min(maximum, 5*(first+1))
    passing = []
    for k in range(actual, maximum+1):
        assert [tip for tip, _ in tape] == tags
        assert check(n, edges, tape) == k
        stats["widths tested"] += 1
        if report_bit(n, edges, first, k, tape):
            passing.append(k)
            stats["widths passing"] += 1
        else:
            assert k > limit
            stats["over limit"] += 1
        if k < maximum:
            longest = max((row for _, row in tape), key=len)
            assert len(longest) == k+1
            x = next(i for i in range(n) if i not in longest)
            tape = [(tip, row if x in row else (x,) + row) for tip, row in tape]
            stats["enlargements"] += 1
    assert passing == list(range(actual, limit+1))


def compare(n, edges, forests, stats):
    graph = set(edges) | {(y, x) for x, y in edges}
    actual = exact_width(n, graph)
    first = next(i for i in range(n+1) if probe(n, graph, i)[0])
    produced = record(n, graph, first+1)
    assert report_bit(n, edges, first, width(produced), produced)
    best = n+1
    for rooted in forests:
        above, _ = rooted
        if not all(x in above[y] or y in above[x] for x, y in edges):
            continue
        k, tape = certificate(edges, rooted)
        stats["comparable"] += 1
        stats["minimum"] += k == actual
        if k < best:
            best, witness = k, tape
    assert best == actual and first <= best <= width(produced)
    width_range(n, edges, first, actual, witness, stats)
    stats["orders"] += 1
    stats["smaller first guess"] += first < actual
    stats["wider producer"] += actual < width(produced)
    return first, best, width(produced)


def main():
    stats = Counter()
    size = None
    for n, edges in cases():
        if n > 5:
            break
        if n != size:
            size = n
            forests = [f for p in product(range(n), repeat=n) if (f := forest(p)) is not None]
            assert len(forests) == ((n+1)**(n-1) if n else 1)
        compare(n, edges, forests, stats)
    print("all small forests", dict(stats))
    # On the seven-chain root the path at zero. On K3,4 use a chain
    # on the first part with the four remaining vertices below its end.
    controls = Counter()
    chain = compare(7, tuple((x, x+1) for x in range(6)),
                    [forest((0, 0, 1, 2, 3, 4, 5))], controls)
    assert controls["widths passing"] == 5 and controls["over limit"] == 1
    biclique = compare(7, tuple(product(range(3), range(3, 7))),
                       [forest((0, 0, 1, 2, 2, 2, 2))], controls)
    assert chain == (0, 1, 4) and biclique == (1, 3, 6)
    assert controls["widths passing"] == 9 and controls["over limit"] == 1
    print("first guess, exact certificate, producer", chain, biclique)
    print("all width ranges", {key: stats[key] + controls[key] for key in
                               ("orders", "enlargements", "widths tested",
                                "widths passing", "over limit")})


if __name__ == "__main__":
    main()
