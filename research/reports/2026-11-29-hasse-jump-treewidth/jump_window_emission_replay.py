"""Emit signed window programs from binary sheets and compare recursive compilation."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from random import Random

from jump_binary_index_replay import round_trip
from jump_catalog_replay import arrange, query_word
from jump_emission_replay import attach
from jump_prefix_replay import extensions
from jump_prefix_template_replay import postorder
from jump_required_subsets_signed_replay import cover_reduction
from jump_sparse_replay import ZERO, add, decode, equal, mask, padded, read, step
from jump_window_replay import compile_tree, execute, sparse_window, split, states


def plus(a, b):
    return add(a[0], b[0]), add(a[1], b[1])


def leaf(bag, routed, fields, target, stats):
    (levels, ins, outs), score = target
    ranks = dict(zip(bag, levels, strict=True))
    guard, heads, tails, total = [], set(), set(), ZERO
    for ((x, y), weight), active in zip(fields, routed, strict=True):
        if active and ranks[x] > ranks[y]:
            stats["order failures"] += 1
            return (), ()
        tied = active and ranks[x] == ranks[y]
        guard.append((not tied, not active or tied))
        if tied:
            if y in heads or x in tails:
                stats["degree conflicts"] += 1
                return (), ()
            heads.add(y)
            tails.add(x)
            total = plus(total, weight)
    if ins != heads or outs != tails:
        stats["slot mismatches"] += 1
        return (), ()
    if not equal(total, score):
        stats["score mismatches"] += 1
        return (), ()
    stats["nonidentical equal codes"] += total != score
    return tuple(guard), ((1 - (len(set(levels)) + len(heads)) % 2, 1),)


@cache
def transfer(bag, left, right, state, x, y):
    """Apply the numerical fork with scores zero after checking the signed sum."""
    levels = state[0]
    start = (levels, frozenset(), frozenset()), (), len(set(levels))
    a = attach(bag, left, start, (x, ()))
    if a is not None:
        b = attach(bag, right, a, (y, ()))
        if b is not None and b[0] == state:
            assert not any(b[1])
            return b[2] % 2
    return None


@cache
def matches(a, b, z):
    return equal(plus(a, b), z)


def join(bag, left, right, target, stats):
    terms = []
    for x, i in left[1]:
        for y, j in right[1]:
            if not matches(x[1], y[1], target[1]):
                continue
            sign = transfer(bag, left[0], right[0], target[0], x[0], y[0])
            if sign is not None:
                terms.append((i + sign, j))
                stats["negative products"] += sign
                stats["cancelling products"] += (
                    not equal(x[1], ZERO) and equal(target[1], ZERO))
    stats["fork products"] += len(terms)
    return (), tuple(terms)


def emit(sheets, fields, queries, stats):
    stack, log, offset = [], [], 0
    for tip, routed, bag, keys in sheets:
        named = [(key, offset + 2*(len(keys)-j)) for j, key in enumerate(keys)]
        right, left = (None, None) if tip else (stack.pop(), stack.pop())
        log.append((bag, named, routed, left, right))
        stack.append((bag, named))
        offset += 2*len(keys)
        stats["tips" if tip else "forks"] += 1
    assert len(stack) == 1
    lines = []
    for bag, named, routed, left, right in log:
        for key, address in reversed(named):
            guard, terms = (leaf(bag, routed, fields, key, stats) if left is None else
                            join(bag, left, right, key, stats))
            assert address == len(lines)+2
            assert all(0 <= i < address and 0 <= j < address for i, j in terms)
            lines.append((guard, tuple((address-1-i, address-1-j) for i, j in terms)))
            lines.append(((), ((address, 0),)))
            stats["empty sums"] += not terms
    assert len(lines) == offset
    flags = [[(2*j+1, equal(key[1], z)) for j, (key, _) in enumerate(stack[0][1])]
             for z in queries]
    transfer.cache_clear()
    matches.cache_clear()
    return lines, flags


def check(n, tree, pattern, stats):
    edges = tree[1]
    weights = {e: pattern[i % len(pattern)] for i, e in enumerate(edges)}
    positions = tuple(product(range(n), repeat=2))
    unit = pattern == (1,)
    if unit:
        raw = [], [[(True,) for _ in range(n)] for _ in range(n)]
    else:
        # Give every noncover a nonzero value. Encode even the zero covers as negative.
        raw = padded([[weights.get((i, j), 17) for j in range(n)] for i in range(n)])
        for (i, j), z in weights.items():
            raw[0][i][j] = z <= 0
    coded = mask(raw, edges)
    fields = [(e, read(coded, *e)) for e in positions]
    scores = [ZERO]
    for i in reversed(range(n)):
        scores = step([ZERO, *(read(coded, i, j) for j in range(n))], scores, stats)
    ordered = arrange(scores)
    window = sparse_window([[weights.get((i, j), 0) for j in range(n)] for i in range(n)])
    assert list(map(decode, ordered)) == sorted(window)
    # The first h requests reuse the generated words exactly as in spectrum.
    if unit:
        assert window <= set(range(n+1))
        requests = [*sorted(window), *range(n+1)]
        labels = [ZERO]
        for _ in range(n):
            labels.append((add(labels[-1][0], (True,)), ()))
        assert list(map(decode, labels)) == list(range(n+1))
        words = ordered + labels
        stats["unit programs"] += 1
    else:
        requests = [*sorted(window), min(window)-1, 0, 0]
        words = ordered + [query_word(z, i) for i, z in enumerate(requests[len(ordered):])]
    sheets = [(not children, tuple(e in es for e in positions) if not children else (),
               bag, list(product(states(bag), ordered))) for bag, es, children in postorder(tree)]
    lines, flags = emit(sheets, fields, words, stats)
    outside = tuple((True, e in edges) for e in positions)
    root, reference, banks, tables = compile_tree(tree, positions, weights, window, requests,
                                                  Counter())
    assert outside == root and flags == banks
    # compile_tree iterates child dictionaries in write order. The emitter scans
    # both lists in key order, reversing the sequence of products within each sum.
    for (guard, terms), (expected, pairs) in zip(lines, reference, strict=True):
        assert guard == expected and terms == pairs[::-1]
    stats["lines"] += len(lines)
    stats["programs"] += 1

    family = {frozenset(e for e, b in zip(edges, bits) if b)
              for bumps in extensions(n, edges)
              for bits in product(*((False, True) if b else (False,) for b in bumps))}
    groups = defaultdict(list)
    for subset in family:
        z = sum(weights[e] for e in subset)
        groups[z].append(tuple(e in subset for e in positions))
    assert groups.keys() <= window

    @cache
    def count(prefix):
        fixed = tuple(zip(positions, prefix))
        bins = Counter(sum(weights[e] for e in subset) for subset in family
                       if all((e in subset) == b for e, b in fixed))
        answer = execute(n, (outside, lines, flags, tables), weights, prefix, fixed, stats)
        assert answer == tuple(bins[z] for z in requests)
        assert sum(answer[:len(ordered)]) == sum(bins.values())
        if unit:
            sizes = Counter(len(subset) for subset in family
                            if all((e in subset) == b for e, b in fixed))
            assert answer[len(ordered):] == tuple(sizes[j] for j in range(n+1))
            stats["size columns"] += n+1
        stats["readouts"] += len(answer)
        stats["spectrum columns"] += len(ordered)
        return answer

    count(())
    count((True,))
    count((False,)*len(positions) + (True,))
    for e in edges:
        count((False,)*positions.index(e) + (True,))
    for j, z in enumerate(requests):
        for i, word in enumerate(sorted(groups[z])):
            round_trip(word, i, lambda prefix: count(prefix)[j], stats)
            stats["negative indices"] += z < 0
            stats["size indices"] += unit and j >= len(ordered)
    count.cache_clear()


def main():
    stats, rng = Counter(), Random(19641)
    cases = []
    for n in range(4):
        pairs = tuple(combinations(range(n), 2))
        orders = {cover_reduction(n, [e for e, bit in zip(pairs, bits) if bit])
                  for bits in product((False, True), repeat=len(pairs))}
        for edges in sorted(orders):
            cases.append((n, (tuple(range(n)), edges, ())))
            if n == 3:
                cases.append((n, split(n, edges, rng)))
    same = ((0,), (), ())
    cases.append((1, ((0,), (), (same, same))))
    # Reorder a two-vertex overlap and require agreement of the two weak orders.
    edge = ((0, 1), ((0, 1),), ())
    cases.append((2, ((1, 0), edge[1], (edge, ((1, 0), (), ())))))
    cases.append((4, ((), ((0, 1), (2, 3)), (edge, ((2, 3), ((2, 3),), ())))))
    es = ((0, 2), (1, 2), (2, 3))
    cases.append((4, ((2,), es, (split(3, es[:2], rng), ((3, 2), es[2:], ())))))
    for n, tree in cases:
        for pattern in ((0,), (1,), (-2, 2, 0), (2**101, -2**101, 1)):
            check(n, tree, pattern, stats)
    assert all(stats[k] for k in ("order failures", "degree conflicts", "slot mismatches",
                                  "score mismatches", "nonidentical equal codes",
                                  "cancelling products", "negative products", "empty sums"))
    print("window emission", dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
