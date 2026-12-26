"""Signed separator tables against extensions and direct sums on every sheet."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from random import Random

from jump_prefix_replay import extensions, rank, unrank
from jump_required_subsets_signed_replay import cover_reduction, weak_orders


stats = Counter()


def schedule(vertices, edges, required, rng):
    """Split off nonadjacent vertices. Each edge belongs to the first possible child."""
    missing = [(x, y) for x, y in combinations(sorted(vertices), 2) if (x, y) not in edges]
    if not missing:
        return tuple(sorted(vertices)), edges, ()
    x, y = rng.choice(missing)
    left, right = vertices - {y}, vertices - {x}
    bag = required | (left & right)
    if rng.randrange(2):
        bag |= {x}
    a = tuple(e for e in edges if set(e) <= left)
    b = tuple(e for e in edges if e not in a)
    assert all(set(e) <= right for e in b)
    stats["forks"] += 1
    order = sorted(bag)
    rng.shuffle(order)
    return tuple(order), edges, (schedule(left, a, bag & left, rng),
                                 schedule(right, b, bag & right, rng))


def code(values):
    return tuple(sum(y <= x for y in values) for x in values)


@cache
def direct(vertices, bag, edges, weights, fixed):
    """Evaluate a whole sheet, carrying signs for all levels, even visible ones."""
    table = Counter()
    for dense in weak_orders(len(vertices)):
        r = dict(zip(vertices, dense))
        if any(r[x] > r[y] for x, y in edges):
            continue
        tied = {e for e in edges if r[e[0]] == r[e[1]]}
        if any((e in tied) != b for e, b in fixed):
            continue
        heads = {y for x, y in tied}
        tails = {x for x, y in tied}
        if len(heads) != len(tied) or len(tails) != len(tied):
            continue
        score = sum(w for e, w in zip(edges, weights) if e in tied)
        state = (code(tuple(r[v] for v in bag)), frozenset(heads.intersection(bag)),
                 frozenset(tails.intersection(bag)))
        table[state, score] += (-1) ** (len(set(dense)) + len(tied))
    return table


@cache
def pair(bag, child, s, t):
    first, a, b = s
    second, c, d = t
    i = tuple(v for v in bag if v in child)
    l = code(tuple(first[bag.index(v)] for v in i))
    r = code(tuple(second[child.index(v)] for v in i))
    if l != r or a & c or b & d:
        return None
    return (first, a | c.intersection(i), b | d.intersection(i)), (-1) ** len(set(l))


def attach(bag, child, left, right):
    table = Counter()
    for (s, x), ls in left.items():
        for (t, y), rt in right.items():
            item = pair(bag, child, s, t)
            if item is not None:
                state, sign = item
                table[state, x + y] += sign * ls * rt
    return table


@cache
def targets(vertices, bag, edges, clipped):
    """Use every attainable rank state, ignoring signs and prescribed choices."""
    top = {}
    for s, x in direct(vertices, bag, edges, clipped, ()):
        top[s] = max(top.get(s, x), x)
    return tuple(top.items())


def prune(table, keys):
    return {(s, x): table.get((s, x), 0) for s, x in keys}


def evaluate(node, weights, fixed, check, trim):
    bag, edges, children = node
    vertices = set(bag)

    def literal():
        return direct(tuple(sorted(vertices)), bag, edges, tuple(weights[e] for e in edges),
                      tuple((e, b) for e, b in fixed if e in edges))

    if not children:
        data = literal()
    else:
        data = direct(tuple(sorted(bag)), bag, (), (), ())
        for child in children:
            sheet, part = evaluate(child, weights, fixed, check, trim)
            assert vertices.intersection(sheet) == set(bag).intersection(child[0])
            if check:
                stats["hidden"] += int(bool(sheet - set(child[0])))
                stats["proper"] += int(not set(bag) <= set(child[0]))
            vertices.update(sheet)
            data = attach(bag, child[0], data, part)
    if trim:
        keys = targets(tuple(sorted(vertices)), bag, edges,
                       tuple(max(0, weights[e]) for e in edges))
        data = prune(data, keys)
        stats["pruned tables"] += 1
        stats["zero targets"] += sum(value == 0 for value in data.values())
    if check and children:
        target = literal()
        if trim:
            target = prune(target, keys)
        assert dict(data) == dict(target), (node, data, target)
        stats["internal tables"] += 1
    return vertices, data


def check_family(n, edges, rng):
    actual = set(extensions(n, edges))
    family = {bits for x in actual for bits in
              product(*((False, True) if b else (False,) for b in x))}
    tree = schedule(set(range(n)), edges, set(), rng)
    m = len(edges)
    for gains in ([1]*m, [0]*m, [-1]*m, [(-2**101, 0, 2**107 + 1)[i % 3] for i in range(m)]):
        weights = dict(zip(edges, gains))

        def score(bits):
            return sum(x for b, x in zip(bits, gains) if b)

        base = max(sum(max(0, x) for b, x in zip(bits, gains) if b) for bits in actual)
        assert max(map(score, family)) == base
        winners = sorted(bits for bits in family if score(bits) == base)

        @cache
        def query(fixed):
            if any(b and e not in weights for e, b in fixed):
                return 0
            expected = Counter(score(bits) for bits in family if
                               all(bits[edges.index(e)] == b for e, b in fixed if e in weights))
            for trim in (False, True):
                seen, table = evaluate(tree, weights, fixed, not fixed, trim)
                assert seen == set(range(n))
                hist = Counter()
                for (_, x), value in table.items():
                    hist[x] += (-1)**n * value
                if not trim:
                    assert hist == expected, (tree, hist, expected)
                    stats["histograms"] += 1
                else:
                    assert hist[base] == expected[base]
                    stats["pruned optima"] += 1
            return hist[base]

        def count(history):
            return query(tuple((edges[i], b) for i, b in history))

        for k in range(m+1):
            for prefix in product((False, True), repeat=k):
                assert count(tuple(reversed(tuple(enumerate(prefix))))) == sum(
                    b[:k] == prefix for b in winners)
                stats["prefixes"] += 1
        if n:
            assert query((((0, 0), True),)) == 0
            assert query((((0, 0), False),)) == len(winners)
        if m:
            assert count(((0, True), (0, False))) == 0
            assert count(((0, True), (0, True))) == count(((0, True),))
        for j, bits in enumerate(winners):
            assert rank(bits, count) == j and unrank(j, m, count) == bits
            stats["winners"] += 1
        targets.cache_clear()
        direct.cache_clear()
    pair.cache_clear()


def main():
    rng = Random(19629)
    for n in range(6):
        pairs = tuple(combinations(range(n), 2))
        graphs = {cover_reduction(n, [e for b, e in zip(mask, pairs) if b])
                  for mask in product((False, True), repeat=len(pairs))}
        for edges in sorted(graphs):
            check_family(n, edges, rng)
            stats["orders"] += 1
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
