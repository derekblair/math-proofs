"""Automatic separator target rows, masks and the order of completed nodes.

Use the automatic replay's probe, split and numerical bag operations. Check
every completed table against literal weak orders on its entire region.
The input uses sign and magnitude. Clip negative weights to zero before
the integer stack calculation, then pad binary scores for deduplication.
This checks numerical keys, not the order of Lean's universe of states.
"""

from collections import Counter
from itertools import accumulate, combinations, product, zip_longest

from jump_automatic_replay import dp, probe, split
from jump_rank_tables_replay import code, direct, targets
from jump_required_subsets_signed_replay import cover_reduction


def word(x, zeros):
    return tuple((x >> i) & 1 for i in range(x.bit_length())) + (0,)*zeros


def value(bits):
    return sum(bit << i for i, bit in enumerate(bits))


def leq(x, y):
    # Scan least-significant bit first. Unequal higher bits override the result.
    ans = True
    for a, b in zip_longest(x, y, fillvalue=0):
        ans = b and ans if a else b or ans
    return bool(ans)


def equal(x, y):
    return leq(x, y) and leq(y, x)


def unique(rows):
    """Keep the last occurrence of a state and numeric score, in input order."""
    seen, kept = {}, []
    for s, bits in reversed(rows):
        words = seen.setdefault(s, [])
        if not any(equal(bits, w) for w in words):
            kept.append((s, bits))
            words.append(bits)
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
    pending = [(True, n, frozenset(range(n)), frozenset(), frozenset(weights))]
    saved, journal = [], []
    for _ in range(3*n+1):
        before = len(pending)
        if pending:
            visit, fuel, region, boundary, mask = pending.pop()
            bag = tuple(sorted(region))
            if not visit:
                rb, right = saved.pop()
                lb, left = saved.pop()
                table = dp["join"](dp["align"](lb, bag, left), dp["align"](rb, bag, right))
                saved.append((bag, table))
            elif fuel == 0 or len(bag) <= 5*k+1:
                table = dp["align"]((), bag, {((), (), ()): (0, frozenset())})
                for u, v in sorted(mask, reverse=True):
                    table = dp["edge_step"](table, bag, u, v, weights[u, v])
                saved.append((bag, table))
            else:
                marks = boundary | set(sorted(region-boundary)[:4*k+1-len(boundary)])
                sep, a, b = split(graph, set(region), marks, k)
                root = marks | sep
                left, right = a | sep, b | sep
                sent = frozenset((u, v) for u, v in mask if u in left and v in left)
                pending.extend([(False, 0, root, (), frozenset()),
                                (True, fuel-1, right, root & right, mask-sent),
                                (True, fuel-1, left, root & left, sent)])
        if len(pending) < before:
            journal.append((visit, mask, saved[-1]))
            stats["tips" if visit else "joins"] += 1
        elif pending:
            assert len(pending) == before+2
            stats["expansions"] += 1
        else:
            assert not before
            stats["idle"] += 1
    assert not pending and len(saved) == 1
    out = []
    for visit, mask, (bag, table) in journal:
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
    return out, kept


def check_root(n, edges, root, expected, stats):
    best = ()
    for _, bits in root:
        if leq(best, bits):
            best = bits
    optimum = max(expected.values())
    assert value(best) == optimum
    # The paired emitter processes the tail first. Earlier sheets may
    # already occupy cells in addition to the two constants.
    next_name = 2 + 2*(n+3)
    names = {}
    for s, _ in reversed(root):
        names[s] = next_name
        next_name += 2
    for j, (s, bits) in enumerate(root):
        assert next_name - 1 - names[s] == 2*j+1
        assert equal(bits, best) == (expected[s] == optimum)
        stats["root flags"] += 1
        stats["eligible"] += int(equal(bits, best))
    # Force each position true after an all-zero prefix in row-major order.
    cover = [[(i, j) in edges for j in range(n)] for i in range(n)]
    mask = [(True, bit) for row in cover for bit in row]
    assert all(off for off, _ in mask) and len(mask) == n*n
    for i, e in enumerate(product(range(n), repeat=2)):
        prefix = (0,)*i + (1,)
        assert all(m[b] for m, b in zip(mask, prefix)) == (e in edges)
        stats["root prefixes"] += 1
        stats["true noncovers"] += int(e not in edges)


def clipped(n, edges, raw):
    # A true sign denotes a negative magnitude. Include zero entries off the covers.
    signed = dict(zip(edges, raw))
    out = {}
    for i, e in enumerate(product(range(n), repeat=2)):
        x = signed.get(e, 0)
        neg, magnitude = x < 0, word(abs(x), i % 4)
        assert (-1 if neg else 1) * value(magnitude) == x
        bits = () if neg else magnitude
        if e in signed:
            out[e] = value(bits)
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
            binary = clipped(n, edges, raw)
            assert binary == weights
            actual, root = trace(n, graph, t+1, binary, stats)
            check_root(n, edges, root, expected[-1][3], stats)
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
