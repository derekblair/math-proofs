"""Binary score ordering, sheet expansion and readouts vs full compilation."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from random import Random

from jump_binary_index_replay import encode, scan
from jump_prefix_replay import extensions
from jump_prefix_template_replay import postorder
from jump_required_subsets_signed_replay import cover_reduction
from jump_separator_program_replay import compile_node
from jump_sparse_replay import ZERO, add, decode, equal, mask, padded, read, step
from jump_target_trace_replay import probe, trace
from jump_window_replay import compile_tree, execute, sparse_window, split, states


@cache
def below(a, x):
    return scan(add(x[0], a[1]), add(a[0], x[1]))[1]


def arrange(scores):
    result = scores
    for a in scores:
        result = [x for x in result if below(a, x)] + [x for x in result if not below(a, x)]
    return result


def query_word(z, i):
    # Represent each requested score with a nonzero offset and distinct padding.
    return encode(max(z, 0)+i+1, i+3), encode(max(-z, 0)+i+1, i+5)


def journal(n, tree, weights, stats):
    if tree[2]:
        # A supplied decomposition exercises joins on bags small enough to enumerate.
        pruned = []
        compile_node(tree, weights, (), [], pruned, Counter())
        for (_, bag, edges, rows), node in zip(pruned, postorder(tree), strict=True):
            yield not node[2], set() if node[2] else set(edges), bag, len(rows)
    else:
        graph = set(weights) | {(y, x) for x, y in weights}
        k = 1 + next(t for t in range(n+1) if probe(n, graph, t)[0])
        clipped = {e: max(0, z) for e, z in weights.items()}
        events, _ = trace(n, graph, k, clipped, Counter())
        stats["automatic"] += 1
        for tip, routed, bag, rows in events:
            assert len(bag) <= 5*k+1
            yield tip, routed, bag, len(rows)


def check(n, tree, matrix, stats):
    edges = tree[1]
    weights = {(i, j): matrix[i][j] for i, j in edges}
    positions = tuple(product(range(n), repeat=2))
    coded = mask(padded(matrix), edges)
    scores = [ZERO]
    for i in reversed(range(n)):
        scores = step([ZERO, *(read(coded, i, j) for j in range(n))], scores, stats)
    ordered = arrange(scores)
    window = sparse_window([[weights.get((i, j), 0) for j in range(n)] for i in range(n)])
    assert list(map(decode, ordered)) == sorted(window)
    requests = [*sorted(window, reverse=True), 0, min(window)-1, 0]
    words = [query_word(z, i) for i, z in enumerate(requests)]
    assert list(map(decode, words)) == requests
    data = compile_tree(tree, positions, weights, window, requests, Counter())
    outside, lines, outputs, sheets = data
    assert outside == tuple((True, e in edges) for e in positions)
    offset = 0
    for (tip, routed, bag, old), (_, expected_bag, es, rows) in zip(
            journal(n, tree, weights, stats), sheets, strict=True):
        assert bag == expected_bag and routed == (set(es) if tip else set())
        keys = list(product(states(bag), ordered))
        decoded = [(s, decode(x)) for s, x in keys]
        assert decoded == list(reversed(rows))
        assert all(rows[r] == offset + 2*(len(keys)-j) for j, r in enumerate(decoded))
        assert old <= len(keys)
        stats["sheets"] += 1
        stats["forks"] += not tip
        stats["pruned rows"] += old
        stats["full rows"] += len(keys)
        offset += 2*len(keys)
    assert offset == len(lines)
    flags = [[(2*j+1, equal(x, z)) for j, (_, x) in enumerate(keys)] for z in words]
    assert flags == outputs
    assert not any(bit for _, bit in flags[-2]) and flags[-1] == flags[-3]
    stats["flags"] += len(keys)*len(words)
    stats["catalogs"] += 1
    feasible = {frozenset(e for e, on in zip(edges, bits) if on)
                for bumps in extensions(n, edges)
                for bits in product(*((False, True) if b else (False,) for b in bumps))}
    for prefix in ((), (True,), (False, True), (False,)*len(positions)+(True,)):
        fixed = tuple(zip(positions, prefix))
        bins = Counter(sum(weights[e] for e in subset) for subset in feasible
                       if all((e in subset) == bit for e, bit in fixed))
        got = execute(n, (outside, lines, flags, sheets), weights, prefix, fixed, stats)
        assert got == tuple(bins[z] for z in requests)
        stats["readouts"] += len(got)


def main():
    stats, rng = Counter(), Random(19640)
    for n in range(4):
        pairs = tuple(combinations(range(n), 2))
        graphs = {cover_reduction(n, [e for e, bit in zip(pairs, bits) if bit])
                  for bits in product((False, True), repeat=len(pairs))}
        for edges in sorted(graphs):
            trees = [(tuple(range(n)), edges, ())]
            if n == 3:
                trees.append(split(n, edges, rng))
            for pattern in ((1,), (0,), (-2, 1, 0), (-2**101, 2**107+1, 0)):
                matrix = [[pattern[(i+2*j) % len(pattern)] for j in range(n)] for i in range(n)]
                for tree in trees:
                    check(n, tree, matrix, stats)
    edges = ((0, 2), (1, 2), (2, 3))
    tree = ((2,), edges, (split(3, edges[:2], rng), ((3, 2), edges[2:], ())))
    check(4, tree, [[i-j for j in range(4)] for i in range(4)], stats)
    assert stats["forks"] and stats["automatic"] and stats["full rows"] > stats["pruned rows"]
    print("catalog", dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
