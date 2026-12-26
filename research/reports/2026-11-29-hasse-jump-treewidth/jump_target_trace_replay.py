"""Automatic separator target rows, masks and the order of completed nodes.

Use the automatic replay's probe, split and numerical bag operations. Check
every completed table against literal weak orders on its entire region.
The stack calculation uses integers, then pads binary scores for deduplication.
This checks numerical keys, not the order of Lean's universe of states.
"""

from collections import Counter
from functools import cache
from itertools import accumulate, combinations, product

from jump_automatic_replay import dp, probe, split
from jump_rank_tables_replay import code, direct, targets
from jump_required_subsets_signed_replay import cover_reduction


def word(x, zeros):
    return tuple((x >> i) & 1 for i in range(x.bit_length())) + (0,)*zeros


def value(bits):
    return sum(bit << i for i, bit in enumerate(bits))


def unique(rows):
    """Keep the last occurrence of a state and numeric score, in input order."""
    seen, kept = set(), []
    for s, bits in reversed(rows):
        key = s, value(bits)
        if key not in seen:
            kept.append((s, bits))
            seen.add(key)
    return kept[::-1]


def check_duplicates():
    # Same states, distinct scores, interleaving and arbitrary high zeroes.
    alphabet = tuple(product((0, 1), (0, 1, 2**107+1)))
    cases = 0
    for size in range(6):
        for keys in product(alphabet, repeat=size):
            rows = [(s, word(x, i)) for i, (s, x) in enumerate(keys)]
            expected = [row for i, row in enumerate(rows) if keys[i] not in keys[i+1:]]
            assert unique(rows) == expected
            cases += 1
    return cases


def literal(region, bag, routed, weights):
    """For long chain regions all weak orders are exactly the possible cuts."""
    vertices, edges = tuple(sorted(region)), tuple(sorted(routed))
    path = tuple(zip(vertices, vertices[1:]))
    if not path or edges != path and edges != tuple((v, u) for u, v in path):
        return dict(targets(vertices, bag, edges, tuple(weights[e] for e in edges)))
    best = {}
    for cuts in product((0, 1), repeat=len(edges)):
        ranks = dict(zip(vertices, accumulate((0, *cuts))))
        tie = [e for e, cut in zip(edges, cuts) if not cut]
        direction = 1 if edges == path else -1
        state = (code(tuple(direction*ranks[v] for v in bag)),
                 frozenset(v for u, v in tie if v in bag),
                 frozenset(u for u, v in tie if u in bag))
        best[state] = max(best.get(state, 0), sum(weights[e] for e in tie))
    return best


def reference(n, graph, k, weights, stats):
    out = []

    def visit(region, boundary, routed):
        tip = len(region) <= 5*k+1
        if tip:
            bag = tuple(sorted(region))
        else:
            marks = boundary | set(sorted(region-boundary)[:4*k+1-len(boundary)])
            sep, a, b = split(graph, region, marks, k)
            bag = tuple(sorted(sep | marks))
            left, right = a | sep, b | sep
            first = {e for e in routed if set(e) <= left}
            second = routed - first
            assert all(set(e) <= right for e in second)
            stats["both sides"] += int(bool(first and second))
            visit(left, left.intersection(bag), first)
            visit(right, right.intersection(bag), second)
        out.append((tip, routed if tip else set(), bag, literal(region, bag, routed, weights)))

    visit(set(range(n)), set(), set(weights))
    return out


def trace(n, graph, k, weights, stats):
    # Recompute each prefix separately, sharing only the numerical operations.
    @cache
    def leaf(bag, mask):
        table = dp["align"]((), bag, {((), (), ()): (0, frozenset())})
        for u, v in sorted(mask, reverse=True):
            table = dp["edge_step"](table, bag, u, v, weights[u, v])
        return table

    def prefix(t):
        pending = [(True, n, frozenset(range(n)), frozenset(), frozenset(weights))]
        saved = []
        for _ in range(t):
            if not pending:
                continue
            visit, fuel, region, boundary, mask = pending.pop()
            bag = tuple(sorted(region))
            if not visit:
                rb, right = saved.pop()
                lb, left = saved.pop()
                table = dp["join"](dp["align"](lb, bag, left), dp["align"](rb, bag, right))
                saved.append((bag, table))
            elif fuel == 0 or len(bag) <= 5*k+1:
                saved.append((bag, leaf(bag, mask)))
            else:
                marks = boundary | set(sorted(region-boundary)[:4*k+1-len(boundary)])
                sep, a, b = split(graph, set(region), marks, k)
                root = marks | sep
                left, right = a | sep, b | sep
                sent = frozenset((u, v) for u, v in mask if u in left and v in left)
                pending.extend([(False, 0, root, (), frozenset()),
                                (True, fuel-1, right, root & right, mask-sent),
                                (True, fuel-1, left, root & left, sent)])
        return pending, saved

    out = []
    before, _ = prefix(0)
    for t in range(1, 3*n+2):
        after, saved = prefix(t)
        if len(after) < len(before):
            visit, _, _, _, mask = before[-1]
            bag, table = saved[-1]
            rows = []
            for (levels, ins, outs), (x, _) in table.items():
                s = (code(levels), frozenset(v for v, b in zip(bag, ins) if b),
                     frozenset(v for v, b in zip(bag, outs) if b))
                rows.append((s, word(x, len(rows) % 4)))
            kept = unique(rows)
            decoded = {s: value(bits) for s, bits in kept}
            assert len(decoded) == len(kept) == len(table)
            out.append((visit, mask, bag, decoded))
            stats["target rows"] += len(kept)
            stats["tips" if visit else "joins"] += 1
        elif after:
            assert len(after) == len(before)+2
            stats["expansions"] += 1
        else:
            assert not before
            stats["idle"] += 1
        before = after
    assert not before and len(saved) == 1
    leaf.cache_clear()
    return out


def instances():
    for n in range(6):
        pairs = tuple(combinations(range(n), 2))
        graphs = {cover_reduction(n, [e for e, b in zip(pairs, mask) if b])
                  for mask in product((False, True), repeat=len(pairs))}
        for edges in sorted(graphs):
            yield n, edges
    for n in (7, 9, 11):
        path = tuple((i, i+1) for i in range(n-1))
        yield n, path
        yield n, tuple((v, u) for u, v in path)
    yield 7, tuple(product(range(3), range(3, 7)))


def main():
    stats = Counter({"duplicate cases": check_duplicates()})
    for n, edges in instances():
        graph = set(edges) | {(v, u) for u, v in edges}
        t = next(i for i in range(n+1) if probe(n, graph, i)[0])
        stats["orders"] += 1
        stats["later guesses"] += int(t > 0)
        mixed = tuple((-2**101, 0, 2**107+1)[i % 3] for i in range(len(edges)))
        for raw in ((1,)*len(edges), (0,)*len(edges), (-1,)*len(edges), mixed):
            weights = {e: max(0, x) for e, x in zip(edges, raw)}
            expected = reference(n, graph, t+1, weights, stats)
            actual = trace(n, graph, t+1, weights, stats)
            assert actual == expected, (n, edges, raw)
            assert len(actual) == 2*probe(n, graph, t)[2]+1
            stats["traces"] += 1
            stats["nested"] += int(len(actual) > 3)
        targets.cache_clear()
        direct.cache_clear()
    assert stats["later guesses"] and stats["both sides"] and stats["nested"]
    assert stats["joins"] == stats["expansions"]
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
