"""Full signed windows, shared memory, and exact-score binary indexing."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from random import Random

from jump_binary_index_replay import round_trip
from jump_prefix_replay import extensions
from jump_prefix_template_replay import flags_size, list_bound, mask_size, passes, postorder
from jump_rank_tables_replay import code, direct, pair
from jump_required_subsets_signed_replay import cover_reduction, weak_orders
from jump_separator_program_replay import NEG, POS, joins, tips


def sparse_window(rows):
    sums = {0}
    for row in reversed(rows):
        choices = {0, *row}
        sums = {a + b for a in choices for b in sums}
    return sums


def check_sparse():
    stats = Counter()
    for n in range(4):
        # Each tuple lists the selected positions of a relation of outdegree at most one.
        selections = [tuple(i*n+j for i, j in enumerate(picks) if j < n)
                      for picks in product(range(n+1), repeat=n)]
        for matrix in product((-2, 0, 1), repeat=n*n):
            rows = [matrix[i*n:(i+1)*n] for i in range(n)]
            actual = sparse_window(rows)
            expected = {sum(matrix[e] for e in s) for s in selections}
            assert actual == expected, (matrix, actual, expected)
            stats["matrices"] += 1
            stats["selections"] += len(selections)
            stats["strict savings"] += len(actual) < 2*sum(map(abs, matrix))+1
    # A single nonzero score can be very far from zero.
    assert sparse_window([(0, -2**101), (0, 0)]) == {-2**101, 0}
    print("sparse", dict(sorted(stats.items())))


@cache
def states(bag):
    """Generate self-counting codes, independently check dense compression."""
    k = len(bag)
    codes = [g for g in product(range(k+1), repeat=k) if code(g) == g]
    assert set(codes) == {code(r) for r in weak_orders(k)}
    slots = tuple(frozenset(x for x, on in zip(bag, bits) if on)
                  for bits in product((False, True), repeat=k))
    return tuple(product(codes, slots, slots))


def at_tip(bag, edges, weights, positions):
    """Compute all nonempty initial terms directly from the code."""
    result = {}
    masks = {}
    for levels, heads, tails in states(bag):
        rank = dict(zip(bag, levels))
        if any(rank[x] > rank[y] for x, y in edges):
            continue
        tied = {e for e in edges if rank[e[0]] == rank[e[1]]}
        if heads != {y for _, y in tied} or tails != {x for x, _ in tied}:
            continue
        if len(heads) != len(tied) or len(tails) != len(tied):
            continue
        row = ((levels, heads, tails), sum(weights[e] for e in tied))
        odd = (len(tied) + len(set(levels))) % 2
        result[row] = [(NEG if odd else POS, POS)]
        masks[row] = tuple((e not in tied, e not in edges or e in tied) for e in positions)
    assert [(r, line[0]) for r, line in sorted(result.items())] == sorted(
        tips(bag, edges, weights, ()))
    return result, masks


def compile_tree(tree, positions, weights, window, requested, stats):
    lines, sheets = [], []

    def visit(node):
        bag, edges, children = node
        region = set(bag)
        if children:
            left, right = (visit(child) for child in children)
            region.update(left[0], right[0])
            terms, masks = defaultdict(list), {}
            for row, term in joins(bag, children, left[1], right[1]):
                if row[1] in window:
                    terms[row].append(term)
                else:
                    stats["discarded sums"] += 1
            stats["forks"] += 1
        else:
            terms, masks = at_tip(bag, edges, weights, positions)
        rows = {}
        for row in reversed(tuple(product(states(bag), sorted(window)))):
            i = len(lines) + 2
            terms_here = terms.get(row, ())
            assert len(terms_here) <= (len(left[1])*len(right[1]) if children else 1)
            line = tuple((i-1-u, i-1-v) for u, v in terms_here)
            lines.append((masks.get(row, ()), line))
            lines.append(((), ((i, 0),)))
            rows[row] = i
            stats["empty rows"] += not line
            stats["products"] += len(line)
        assert len(rows) == len(states(bag))*len(window)
        assert terms.keys() <= rows.keys()
        sheets.append((tuple(sorted(region)), bag, edges, rows))
        return region, rows

    _, root = visit(tree)
    outside = tuple((True, e in weights) for e in positions)
    banks = [[(len(lines)+1-i, s == z) for (_, s), i in reversed(root.items())]
             for z in requested]
    stats["programs"] += 1
    stats["lines"] += len(lines)
    return outside, lines, banks, sheets


def check_size(n, tree, data, h, m, stats):
    outside, lines, banks, sheets = data
    k = max(len(bag) for bag, _, _ in postorder(tree))
    a = (k+1)**k * 4**k * h
    s, d = 2*(2*n+1)*a, a**3+a+1
    assert len(lines) == 2*sum(len(rows) for _, _, _, rows in sheets) <= s
    assert len(banks) == m and all(len(flags) <= a for flags in banks)
    assert all(i == 2*j+1 for flags in banks for j, (i, _) in enumerate(flags))
    size = n+1 + mask_size(outside) + 1 + 1 + sum(flags_size(f)+1 for f in banks) + 3
    for t, (mask, line) in enumerate(lines):
        assert len(mask) in (0, n*n) and len(line) <= d
        assert all(0 <= i < t+2 and 0 <= j < t+2 for i, j in line)
        size += 2 + sum(mask_size(mask) + i+j+5 for i, j in line)
    g = list_bound(n*n, 5)
    prog = list_bound(s, list_bound(d, g+2*s+6))
    assert size <= n+1 + g + prog + list_bound(m, list_bound(a, s+5)) + 3
    stats["max packet size"] = max(stats["max packet size"], size)


def execute(n, data, weights, prefix, fixed, stats):
    outside, lines, banks, sheets = data
    low = (1 << (2*n+1)) - 1
    ints, words = [-1, 1], [low, 1]
    for mask, line in lines:
        a = b = 0
        if not mask or passes(mask, prefix):
            for i, j in line:
                a += ints[-1-i] * ints[-1-j]
                b = (b + words[-1-i] * words[-1-j]) & low
        assert b == a & low
        ints.append(a)
        words.append(b)
    stats["memories"] += 1

    for vertices, bag, edges, rows in sheets:
        truth = direct(vertices, bag, edges, tuple(weights[e] for e in edges),
                       tuple((e, x) for e, x in fixed if e in edges))
        assert truth.keys() <= rows.keys()
        for r, i in rows.items():
            assert ints[i] == truth[r] and ints[i+1] == -truth[r]
        stats["checked pairs"] += len(rows)

    sign = len(lines) + n % 2
    ok = passes(outside, prefix)
    result = []
    for flags in banks:
        total = sum(ints[-1-sign]*ints[-1-i] for i, on in flags if on and ok)
        out = sum(words[-1-sign]*words[-1-i] for i, on in flags if on and ok) & low
        assert 0 <= total <= 1 << (2*n) and out == total
        result.append(out)
    return tuple(result)


def check(n, tree, stats, cursor):
    edges = tree[1]
    positions = tuple(product(range(n), repeat=2))
    feasible = {frozenset(e for e, b in zip(edges, bits) if b)
                for bumps in extensions(n, edges)
                for bits in product(*((False, True) if b else (False,) for b in bumps))}
    for pattern in ((1,), (0,), (-1,), (-2, 1, 0), (-2**101, 2**107+1, 0)):
        weights = {e: pattern[i % len(pattern)] for i, e in enumerate(edges)}
        if pattern == (1,):
            window = set(range(n+1))
        elif pattern[0] < -100:
            window = sparse_window([tuple(weights.get((i, j), 0) for j in range(n))
                                    for i in range(n)])
        else:
            bound = sum(map(abs, weights.values()))
            window = set(range(-bound, bound+1))
        requested = sorted(window) + [0, min(window)-1, 0]
        data = compile_tree(tree, positions, weights, window, requested, stats)
        check_size(n, tree, data, len(window), len(requested), stats)
        groups = defaultdict(list)
        for subset in feasible:
            z = sum(weights[e] for e in subset)
            groups[z].append(tuple(e in subset for e in positions))
        assert groups.keys() <= window

        @cache
        def count(prefix):
            fixed = tuple(zip(positions, prefix))
            reply = execute(n, data, weights, prefix, fixed, stats)
            expected = tuple(sum(w[:len(fixed)] == prefix[:len(fixed)] for w in groups[z])
                             for z in requested)
            assert reply == expected, (tree, weights, prefix, reply, expected)
            stats["readouts"] += len(reply)
            stats["zeros"] += reply.count(0)
            return reply

        count(())
        count((True,))
        count((False,)*len(positions) + (True, True))
        for z in sorted(window):
            j = requested.index(z)
            for i, word in enumerate(sorted(groups[z])):
                round_trip(word, i, lambda prefix: count(prefix)[j], cursor)
                stats["negative indices"] += z < 0
                count(word)
        count.cache_clear()
        direct.cache_clear()
    pair.cache_clear()


def split(n, edges, rng):
    # Both children contain the common vertex. Assign an isolated endpoint
    # to each side when the order has fewer than two covers.
    x, y = next(e for e in combinations(range(n), 2) if e not in edges)
    z, = set(range(n)) - {x, y}
    left = tuple(e for e in edges if y not in e)
    right = tuple(e for e in edges if e not in left)

    def tip(u, es):
        bag = [u, z]
        rng.shuffle(bag)
        return tuple(bag), es, ()

    return (z,), edges, (tip(x, left), tip(y, right))


def main():
    check_sparse()
    stats, cursor, rng = Counter(), Counter(), Random(19639)
    for n in range(4):
        pairs = tuple(combinations(range(n), 2))
        graphs = {cover_reduction(n, [e for e, b in zip(pairs, bits) if b])
                  for bits in product((False, True), repeat=len(pairs))}
        for edges in sorted(graphs):
            stats["orders"] += 1
            check(n, (tuple(range(n)), edges, ()), stats, cursor)
            if n == 3:
                check(n, split(n, edges, rng), stats, cursor)
    # An empty intersection and a nested fork with both incoming and outgoing slots.
    check(4, ((), ((0, 1), (2, 3)), (((0, 1), ((0, 1),), ()), ((2, 3), ((2, 3),), ()))),
          stats, cursor)
    es = ((0, 2), (1, 2), (2, 3))
    check(4, ((2,), es, (split(3, es[:2], rng), ((3, 2), es[2:], ()))), stats, cursor)
    assert stats["negative indices"] and stats["discarded sums"] and stats["empty rows"]
    print("window", dict(sorted(stats.items())))
    print("cursor", dict(sorted(cursor.items())))


if __name__ == "__main__":
    main()
