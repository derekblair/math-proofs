"""Compare every signed table with full weak-order cells on small pieces."""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path

from urm_nice import normalize

spec = spec_from_file_location("signed", Path(__file__).with_name("urm-signed-count-replay.py"))
signed = module_from_spec(spec)
spec.loader.exec_module(signed)
core = signed.K


def tables(program, weights, required, forbidden):
    pending = {}
    for i, node in enumerate(program):
        sides = [pending.pop(j) for j in node.children]
        if not sides:
            table = {((), ()): (0, (1,))}
        elif node.edge:
            e = node.edge
            table = signed.edge(node.bag, sides[0], *e, e in required,
                                e in forbidden, weights[e])
        elif len(sides) == 2:
            table = signed.join(node.bag, *sides)
        else:
            table = signed.align(program[node.children[0]].bag, node.bag, sides[0])
        pending[i] = table
        yield table


def assignments(bag, matching):
    """Matched pairs are single variables. Uncovered terminals may be inactive."""
    covered = set().union(*matching)
    optional = sorted(set(bag) - covered)
    for size in range(len(optional) + 1):
        for extra in combinations(optional, size):
            blocks = list(matching) + [(v,) for v in extra]
            for values in product(range(len(blocks)), repeat=len(blocks)):
                if set(values) == set(range(len(set(values)))):
                    yield {v: r for block, r in zip(blocks, values) for v in block}


def safe(edges, matching, ranks):
    """Test every selected occurrence by reachability without it at its threshold."""
    for edge in matching:
        a, b = edge
        reached = {a}
        while True:
            old = len(reached)
            for u, v in edges:
                if (u, v) != edge and min(ranks.get(u, -1), ranks.get(v, -1)) >= ranks[a]:
                    if u in reached or v in reached:
                        reached.update((u, v))
            if len(reached) == old:
                break
        if b in reached:
            return False
    return True


def trace(program, i, matching, ranks):
    """Replay one concrete assignment, keeping the actual rank behind each pin."""
    node = program[i]
    forest = []
    for j in node.children:
        child = trace(program, j, matching, ranks)
        if child is None:
            return None
        (_, segments), pins = child
        offset = min((v for e in forest for v in e[:2]), default=0)
        offset = min(0, offset)
        for u, v, r, f in segments:
            forest.append((u + offset if u < 0 else u, v + offset if v < 0 else v, pins[r], f))
    if node.edge and all(v in ranks for v in node.edge):
        u, v = node.edge
        forest.append((u, v, min(ranks[u], ranks[v]), int(node.edge not in matching)))
    forest = core.kruskal(forest)
    if forest is None:
        return None
    # Degrees do not affect canonicalization. Recover them from the piece once at output.
    vertices = tuple((ranks.get(v, -1), 0) for v in node.bag)
    key, pins = core.compress(node.bag, vertices, forest, report_retained=True)
    return key, sorted(pins)


def direct(program, i, edges, weights, required, forbidden, stats):
    bag = program[i].bag
    result = {}
    for matching in core.matchings(edges):
        if (required & edges) - matching or forbidden & matching:
            continue
        weight = sum(weights[e] for e in matching)
        covered = set().union(*matching)
        for ranks in assignments(bag, matching):
            stats["cells"] += 1
            run = trace(program, i, matching, ranks)
            assert (run is not None) == safe(edges, matching, ranks)
            if run is None:
                stats["rejected"] += 1
                continue
            (vertices, segments), pins = run
            key = tuple((r, int(v in covered)) for v, (r, _) in zip(bag, vertices)), segments
            if key not in result or result[key][0] < weight:
                result[key] = weight, Counter()
            if result[key][0] == weight:
                hidden = set(ranks.values()) - set(pins)
                result[key][1][len(matching)] += (-1)**(len(hidden) + len(matching))
    return result


def check(n, edges, bags, parents, stats):
    program = normalize(n, edges, bags, parents)
    assert not program[-1].bag
    assert Counter(node.edge for node in program if node.edge) == Counter(edges)
    assert max(len(node.bag) for node in program) <= max(map(len, bags))
    for node in program:
        inputs = [program[j].bag for j in node.children]
        if not inputs:
            assert not node.bag
        elif node.edge or len(inputs) == 2:
            assert all(bag == node.bag for bag in inputs)
            if node.edge:
                assert set(node.edge) <= set(node.bag)
        else:
            assert len(set(node.bag) ^ set(inputs[0])) == 1
    costs = {e: (-7, 0, 2**100, 3)[j % 4] for j, e in enumerate(edges)}
    cases = [({e: 0 for e in edges}, set(), set()), (costs, set(), set())]
    if edges:
        cases.append((costs, set(edges[:1]), set(edges[1:2])))
    for weights, required, forbidden in cases:
        pieces = []
        for i, table in enumerate(tables(program, weights, required, forbidden)):
            node = program[i]
            piece = set().union(*(pieces[j] for j in node.children))
            if node.edge:
                piece.add(node.edge)
            pieces.append(piece)
            expected = direct(program, i, piece, weights, required, forbidden, stats)
            actual = {k: (w, Counter(dict(enumerate(p)))) for k, (w, p) in table.items()}
            assert actual == expected, (edges, i, actual, expected)
            stats["tables"] += 1
            stats["keys"] += len(actual)
            stats["joins"] += len(node.children) == 2
        good = [m for m in core.matchings(edges) if required <= m and not forbidden & m
                and core.unique_matching(edges, m)]
        if good:
            score = lambda m: sum(weights[e] for e in m)
            best = max(map(score, good))
            assert actual == {((), ()): (best, Counter(len(m) for m in good if score(m) == best))}
        else:
            assert not actual
        stats["roots"] += 1


def main():
    stats = Counter()
    check(0, [], [()], [None], stats)
    for bags in [[range(4)], [(0, 1), (0, 1, 2), (0, 1, 3)]]:
        pairs = sorted(set().union(*(set(combinations(bag, 2)) for bag in bags)))
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
            check(4, edges, bags, [None] + [0] * (len(bags) - 1), stats)
    check(5, [(i, j) for i in range(2) for j in range(2, 5)],
          [(0, 1), (0, 1, 2), (0, 1, 3), (0, 1, 4)], [None, 0, 0, 0], stats)
    # Two suppressed paths can carry independent bottlenecks into the join.
    check(6, [(0, 2), (2, 3), (1, 3), (0, 4), (4, 5), (1, 5)],
          [(0, 1), (0, 1, 2, 3), (0, 1, 4, 5)], [None, 0, 0], stats)
    # Both private degree-three centers can survive as anonymous vertices.
    check(5, [(i, j) for i in range(3) for j in (3, 4)],
          [(0, 1, 2), (0, 1, 2, 3), (0, 1, 2, 4)], [None, 0, 0], stats)
    for edges, bags, parents in [
        ([], [(0,), (), (0, 1)], [None, 0, 1]),
        ([(0, 1)], [(0,), (1,)], [None, 0]),
        ([(0, 1)] * 2, [(0, 1)], [None]),
        ([], [(0,)], [None]),
        ([], [(0,), (1,)], [None, 1]),
    ]:
        try:
            normalize(2, edges, bags, parents)
        except ValueError:
            stats["invalid"] += 1
        else:
            raise AssertionError((edges, bags, parents))
    print(stats)


if __name__ == "__main__":
    main()
