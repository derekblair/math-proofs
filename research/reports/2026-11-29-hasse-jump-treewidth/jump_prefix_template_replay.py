"""Reuse one masked separator program for every matrix prefix and index."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from random import Random

from jump_binary_index_replay import round_trip
from jump_prefix_replay import extensions
from jump_rank_tables_replay import direct, pair, schedule, targets
from jump_required_subsets_signed_replay import cover_reduction
from jump_separator_program_replay import compile_node


def postorder(node):
    for child in node[2]:
        yield from postorder(child)
    yield node


def template(tree, positions, weights, stats):
    """The bag code determines every tie at a tip, even with equal scores."""
    lines, sheets = [], []
    _, root = compile_node(tree, weights, (), lines, sheets, Counter())
    guards = [()] * len(lines)
    for node, sheet in zip(postorder(tree), sheets, strict=True):
        bag, edges, children = node
        assert (bag, edges) == sheet[1:3]
        if children:
            continue
        for ((levels, _, _), _), address in sheet[3].items():
            ranks = dict(zip(bag, levels))
            # Creation indices 0 and 1 are occupied by the two constants.
            guards[address-2] = tuple(
                (ranks[x] != ranks[y], ranks[x] == ranks[y]) if (x, y) in edges
                else (True, True) for x, y in positions)
            stats["tip products"] += len(lines[address-2])
    plan = [[(guard, term) for term in line] for guard, line in zip(guards, lines)]
    top = max(score for _, score in root)
    flags = [(len(plan)+1-i, score == top) for (_, score), i in root.items()]
    outside = tuple((True, edge in weights) for edge in positions)
    stats["templates"] += 1
    stats["lines"] += len(plan)
    return outside, plan, flags


def passes(mask, prefix):
    return all(allowed[bit] for allowed, bit in zip(mask, prefix))


def specialize(template_data, prefix):
    outside, plan, flags = template_data
    accept = passes(outside, prefix)
    lines = [[term for mask, term in line if not mask or passes(mask, prefix)]
             for line in plan]
    return lines, [(i, on and accept) for i, on in flags]


def fresh(tree, positions, weights, prefix, top):
    """Recompile the same prefix with the previous decision-list compiler."""
    fixed = tuple(reversed(tuple(zip(positions, prefix))))
    lines = []
    _, root = compile_node(tree, weights, fixed, lines, [], Counter())
    accept = all(not bit or edge in weights for edge, bit in fixed)
    return lines, [(len(lines)+1-i, score == top and accept)
                   for (_, score), i in root.items()]


def list_bound(length, entry):
    return length * (entry + 1) + 1


def mask_size(mask):
    return 1 + sum(a + b + 4 for a, b in mask)


def flags_size(flags):
    return 1 + sum(i + bit + 4 for i, bit in flags)


def check_size(n, tree, data, stats):
    outside, plan, flags = data
    # Random splits need not meet the automatic search's fork bound.
    # Test the line and operand bounds directly with the observed bag size.
    k = max(len(bag) for bag, _, _ in postorder(tree))
    a = (k+1)**k * 4**k
    s, d = 2*(2*n+1)*a, a**3+a+1
    assert len(plan) <= s and len(flags) <= a and len(outside) == n*n
    assert all(0 <= i < len(plan)+2 for i, _ in flags)
    size = n+1 + mask_size(outside) + 1 + flags_size(flags) + 3
    for index, line in enumerate(plan):
        assert len(line) <= d
        size += 2  # Outer cons and inner nil.
        for mask, (i, j) in line:
            assert len(mask) in (0, n*n) and 0 <= i < index+2 and 0 <= j < index+2
            size += mask_size(mask) + i+j+5
    g = list_bound(n*n, 5)
    assert size <= n+1 + g + list_bound(s, list_bound(d, g+2*s+6)) + list_bound(a, s+5) + 3
    stats["largest template"] = max(stats["largest template"], size)
    return n+1 + list_bound(s, list_bound(d, 2*s+5)) + list_bound(a, s+5) + 2


def evaluate(n, lines, flags, budget, stats):
    """Check each fixed-width cell against its integer value while sizing the job."""
    low = (1 << (2*n+1)) - 1
    integers, words = [-1, 1], [low, 1]
    size = n+1 + 1 + flags_size(flags) + 2
    for line in lines:
        size += 2
        total = value = 0
        for i, j in line:
            total += integers[-1-i] * integers[-1-j]
            value = (value + words[-1-i] * words[-1-j]) & low
            size += i+j+4
        assert value == total & low
        integers.append(total)
        words.append(value)
    assert size <= budget
    stats["largest job"] = max(stats["largest job"], size)
    sign = len(lines) + n % 2
    total = sum(integers[-1-sign] * integers[-1-i] for i, on in flags if on)
    value = sum(words[-1-sign] * words[-1-i] for i, on in flags if on) & low
    assert 0 <= total <= 1 << (2*n) and value == total
    return value


def check(n, tree, positions, weights, family, stats, cursor):
    data = template(tree, positions, weights, stats)
    budget = check_size(n, tree, data, stats)
    scores = {subset: sum(weights[e] for e in subset) for subset in family}
    top = max(scores.values())
    winners = sorted(tuple(e in subset for e in positions)
                     for subset, score in scores.items() if score == top)

    # Compare every line and flag for the empty prefix, a winner, a rejected
    # diagonal bit and both branches at the first actual cover.
    sample = {(), winners[0]}
    if n:
        sample.add((True,))
    if weights:
        first = positions.index(next(iter(weights)))
        sample.update((False,)*first + (bit,) for bit in (False, True))

    @cache
    def count(prefix):
        lines, flags = specialize(data, prefix)
        if prefix in sample:
            assert (lines, flags) == fresh(tree, positions, weights, prefix, top)
            stats["fresh comparisons"] += 1
        got = evaluate(n, lines, flags, budget, stats)
        assert got == sum(w[:len(prefix)] == prefix for w in winners), (tree, weights, prefix)
        stats["distinct prefixes"] += 1
        stats["empty replies"] += got == 0
        return got

    for prefix in sample:
        count(prefix)
    # Branch exhaustively at covers and check a forbidden 1 at every noncover.
    available = [()]
    for i, edge in enumerate(positions):
        if edge in weights:
            available = [w + (b,) for w in available for b in (False, True)]
            for w in available:
                count(w)
        else:
            count((False,)*i + (True,))
            available = [w + (False,) for w in available]
    for w in available:
        count(w)
    for index, word in enumerate(winners):
        round_trip(word, index, count, cursor)
    count.cache_clear()
    targets.cache_clear()
    direct.cache_clear()


def main():
    rng = Random(19636)
    stats, cursor = Counter(), Counter()
    for n in range(6):
        positions = tuple(product(range(n), repeat=2))
        pairs = tuple(combinations(range(n), 2))
        graphs = {cover_reduction(n, [e for e, b in zip(pairs, mask) if b])
                  for mask in product((False, True), repeat=len(pairs))}
        for edges in sorted(graphs):
            tree = schedule(set(range(n)), edges, set(), rng)
            family = {frozenset(e for e, b in zip(edges, bits) if b)
                      for bumps in extensions(n, edges)
                      for bits in product(*((False, True) if b else (False,) for b in bumps))}
            m = len(edges)
            for gains in ([1]*m, [0]*m, [-1]*m, [(-2**101, 0, 2**107+1)[i % 3] for i in range(m)]):
                check(n, tree, positions, dict(zip(edges, gains)), family, stats, cursor)
            pair.cache_clear()
            stats["orders"] += 1
    assert stats["orders"] == 408 and stats["templates"] == 4 * stats["orders"]
    print("templates", dict(sorted(stats.items())))
    print("cursor", dict(sorted(cursor.items())))


if __name__ == "__main__":
    main()
