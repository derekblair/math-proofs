"""Compare signed prefix masses with literal extensions and index all winners."""

from collections import Counter
from itertools import combinations, permutations, product

from jump_required_subsets_signed_replay import cover_reduction, rank_choices


def extensions(n, edges):
    for word in permutations(range(n)):
        pos = {u: i for i, u in enumerate(word)}
        if all(pos[u] < pos[v] for u, v in edges):
            yield tuple(pos[u] + 1 == pos[v] for u, v in edges)


def rank(bits, count):
    history = ()
    value = 0
    for i, b in enumerate(bits):
        if b:
            value += count(((i, False),) + history)
        history = ((i, b),) + history
    return value


def unrank(value, size, count):
    history = ()
    for i in range(size):
        zero = count(((i, False),) + history)
        b = value >= zero
        if b:
            value -= zero
        history = ((i, b),) + history
    assert value == 0
    return tuple(b for _, b in reversed(history))


def check(n, edges):
    actual = set(extensions(n, edges))
    required = {bits for x in actual for bits in product(*((False, True) if b else (False,)
                                                           for b in x))}
    cells = Counter()
    for r, _, _, selected in rank_choices(n, edges):
        bits = tuple(r[u] == r[v] for u, v in edges)
        cells[bits] += (-1) ** (n + selected + len(set(r)))
    assert dict(cells) == {b: 1 for b in required}
    m = len(edges)
    comparisons = indexed = 0
    for weights in ([1]*m, [0]*m, [-1]*m,
                    [(-2**101, 0, 2**107 + 1)[i % 3] for i in range(m)]):
        def score(bits):
            return sum(w for w, b in zip(weights, bits) if b)

        optimum = max(map(score, required))
        clipped = max(sum(max(w, 0) for w, b in zip(weights, x) if b) for x in actual)
        assert optimum == clipped
        winners = sorted(b for b in required if score(b) == optimum)

        def count(history):
            return sum(v for bits, v in cells.items()
                       if score(bits) == clipped and all(bits[i] == b for i, b in history))

        for k in range(m + 1):
            for prefix in product((False, True), repeat=k):
                assert count(tuple(reversed(tuple(enumerate(prefix))))) == sum(
                    b[:k] == prefix for b in winners)
                comparisons += 1
        if m:
            assert count(((0, False), (0, True))) == 0
        for i, bits in enumerate(winners):
            assert rank(bits, count) == i
            assert unrank(i, m, count) == bits
            indexed += 1
    return comparisons, indexed


def main():
    orders = comparisons = indexed = 0
    for n in range(6):
        pairs = tuple(combinations(range(n), 2))
        graphs = {cover_reduction(n, [e for b, e in zip(mask, pairs) if b])
                  for mask in product((False, True), repeat=len(pairs))}
        for edges in graphs:
            c, i = check(n, edges)
            orders += 1
            comparisons += c
            indexed += i
    print(f"{orders} orders, {4*orders} weight cases, {comparisons} prefix counts, "
          f"{indexed} ranked and recovered winners")


if __name__ == "__main__":
    main()
