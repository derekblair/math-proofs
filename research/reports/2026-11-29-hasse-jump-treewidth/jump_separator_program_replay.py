"""Compile separator rows to signed programs and compare with literal extensions."""

from collections import Counter
from itertools import combinations, product
from random import Random

from jump_count_program_replay import Plan
from jump_prefix_replay import extensions
from jump_rank_tables_replay import code, direct, pair, schedule, targets
from jump_required_subsets_signed_replay import cover_reduction, rank_choices, weak_orders

# Absolute addresses of the initial cells, in creation order.
NEG, POS = 0, 1


def tips(bag, edges, weights, fixed):
    """A dense order contributes a signed unit when all its local tests pass."""
    local = [(bag.index(u), bag.index(v)) for u, v in edges]
    for ranks, ins, outs, size in rank_choices(len(bag), local):
        tied = {e for e, (i, j) in zip(edges, local) if ranks[i] == ranks[j]}
        if any((e in tied) != b for e, b in fixed if e in edges):
            continue
        state = (code(ranks), frozenset(v for v, x in zip(bag, ins) if x),
                 frozenset(v for v, x in zip(bag, outs) if x))
        score = sum(weights[e] for e in tied)
        sign = NEG if (size + len(set(ranks))) % 2 else POS
        yield (state, score), (sign, POS)


def joins(bag, children, left, right):
    """Compatibility and scores use only the child keys. Wires are absolute."""
    for ranks in weak_orders(len(bag)):
        base = (code(ranks), frozenset(), frozenset())
        sign = (-1) ** len(set(ranks))
        for (s, x), i in left.items():
            a = pair(bag, children[0][0], base, s)
            if a is None:
                continue
            for (t, y), j in right.items():
                b = pair(bag, children[1][0], a[0], t)
                if b is not None:
                    negative = sign * a[1] * b[1] < 0
                    yield (b[0], x+y), (i + negative, j)


def emit(lines, terms):
    here = len(lines) + 2
    line = [(here-1-i, here-1-j) for i, j in terms]
    assert all(0 <= i < here and 0 <= j < here for i, j in line)
    lines.append(line)
    return here


def compile_node(node, weights, fixed, lines, sheets, stats):
    bag, edges, children = node
    vertices = set(bag)
    limit = len(weak_orders(len(bag)))
    if children:
        a, left = compile_node(children[0], weights, fixed, lines, sheets, stats)
        b, right = compile_node(children[1], weights, fixed, lines, sheets, stats)
        vertices.update(a, b)
        terms = joins(bag, children, left, right)
        limit *= len(left) * len(right)
        stats["forks"] += 1
        if children[0][1] and children[1][1]:
            stats["forks with edges on both sides"] += 1
    else:
        terms = tips(bag, edges, weights, fixed)
    labels = tuple(sorted(vertices))
    keys = targets(labels, bag, edges, tuple(max(0, weights[e]) for e in edges))
    assert len(keys) <= len(bag)**len(bag) * 4**len(bag)
    groups = {r: [] for r in keys}
    for r, term in terms:
        if r in groups:
            groups[r].append(term)
    assert sum(map(len, groups.values())) <= limit
    rows = {}
    for r, group in groups.items():
        i = emit(lines, group)
        j = emit(lines, [(NEG, i)])
        assert j == i + 1
        rows[r] = i
        if children:
            stats["join products"] += len(group)
            # Rows start on even offsets, with their negations one cell later.
            stats["negated join products"] += sum(u % 2 for u, _ in group)
    sheets.append((labels, bag, edges, rows))
    return vertices, rows


def query(n, tree, weights, fixed, top, stats):
    lines, sheets = [], []
    seen, root = compile_node(tree, weights, fixed, lines, sheets, stats)
    assert seen == set(range(n))
    assert len(lines) == 2 * sum(len(rows) for _, _, _, rows in sheets)
    assert max(x for _, x in root) == top
    outside = all(not b or e in weights for e, b in fixed)
    flags = [(len(lines)+1-i, outside and x == top) for (_, x), i in root.items()]
    assert all(0 <= i < len(lines)+2 for i, _ in flags)

    # Evaluate after compilation. Compare both signs of every row, including
    # rows removed by conditioning, with the direct sum on that whole sheet.
    plan = Plan(2*n+1)
    for line in lines:
        plan.push(line)
    for labels, bag, edges, rows in sheets:
        table = direct(labels, bag, edges, tuple(weights[e] for e in edges),
                       tuple((e, b) for e, b in fixed if e in edges))
        for r, i in rows.items():
            assert plan.ints[i:i+2] == [table[r], -table[r]]
            stats["zero rows"] += table[r] == 0
    stats["lines"] += len(lines)
    return plan.finish(n, flags)


def check(n, edges, rng, stats):
    tree = schedule(set(range(n)), edges, set(), rng)
    family = {frozenset(e for e, on in zip(edges, bits) if on)
              for bumps in extensions(n, edges)
              for bits in product(*((False, True) if b else (False,) for b in bumps))}
    m = len(edges)
    for gains in ([1]*m, [0]*m, [-1]*m, [(-2**101, 0, 2**107+1)[i % 3] for i in range(m)]):
        weights = dict(zip(edges, gains))
        scores = {s: sum(weights[e] for e in s) for s in family}
        top = max(scores.values())
        winners = [s for s, x in scores.items() if x == top]

        def compare(fixed):
            expected = sum(all((e in s) == b for e, b in fixed) for s in winners)
            assert query(n, tree, weights, fixed, top, stats) == expected, (tree, gains, fixed)
            stats["empty replies"] += expected == 0

        for k in range(m+1):
            for prefix in product((False, True), repeat=k):
                compare(tuple(zip(edges, prefix)))
                stats["prefixes"] += 1
        if n:
            absent = next((e for e in combinations(range(n), 2) if e not in weights), (0, 0))
            for b in (False, True):
                compare(((absent, b),))
                stats["noncovers"] += 1
        if m:
            for b in (False, True):
                compare(((edges[0], True), (edges[0], b)))
                stats["conflicts" if not b else "repeats"] += 1
        targets.cache_clear()
        direct.cache_clear()
    pair.cache_clear()


def main():
    rng = Random(19635)
    stats = Counter()
    for n in range(6):
        pairs = tuple(combinations(range(n), 2))
        graphs = {cover_reduction(n, [e for e, b in zip(pairs, mask) if b])
                  for mask in product((False, True), repeat=len(pairs))}
        for edges in sorted(graphs):
            check(n, edges, rng, stats)
            stats["orders"] += 1
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
