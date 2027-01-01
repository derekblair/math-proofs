"""Check numerical incidence rows and the strict fold for exact width values.

For tiny widths the local sentinel is computed by the forest criterion.
The decision test eliminates only vertices of the numbered incidence graph.
Permutation minima on the original graph supply independent expected values.
"""

from collections import Counter
from functools import cache
from itertools import permutations, product

from jump_profiles_replay import covers, orders, rename
from jump_width_incidence_replay import direct, incidence, width


def cell(rel, n, x, y):
    # Unary subtraction truncates at zero. There are no entries when n = 0.
    i, j = divmod(max(0, y - n), n)
    return x < n and n <= y and (x == i or ((i, j) in rel and x == j))


def question(rel, n):
    size = n + n*n
    rows = [0] * size
    for x, y in product(range(size), repeat=2):
        if cell(rel, n, x, y):
            assert x < n <= y
            rows[x] |= 1 << y
            rows[y] |= 1 << x
    assert tuple(rows) == incidence(n, rel)
    return tuple(rows)


def local(n, edges):
    if not edges:
        return 0
    components = list(range(n))
    for x, y in edges:
        a, b = components[x], components[y]
        if a == b:
            return 2
        components = [a if v == b else v for v in components]
    return 1


@cache
def decide(k, rows):
    return width(rows) <= k


def check(n, arcs, stats):
    simple = frozenset((min(i, j), max(i, j)) for i, j in arcs)
    low = local(n, simple)
    i = 0
    calls = []
    for _ in range(n if low == 2 else 0):
        k = i + 2
        both = simple | {(j, i) for i, j in simple}
        answer = decide(k, question(both, n))
        calls.append((k, answer))
        if not answer:
            i += 1

    w = direct(n, simple)
    assert low == min(2, w) and i == max(0, w - 2) and low + i == w
    if w <= 1:
        assert not calls
        stats['local'] += 1
    else:
        assert calls == [(k, False) for k in range(2, w)] + [(w, True)] * (n-w+2)
        stats['first successes'] += 1
        stats['strict repeats'] += n-w+1
        stats['rejections'] += w-2
        stats['calls'] += len(calls)
    stats['orders'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    stats = Counter()
    for n in range(5):
        pairs = tuple(product(range(n), repeat=2))
        for mask in range(1 << len(pairs)):
            raw = {p for i, p in enumerate(pairs) if mask >> i & 1}
            question(raw, n)
            stats['relations'] += 1
            stats['cells'] += (n+n*n)**2
    assert stats['relations'] == 66067
    print('arbitrary numbered relations through four vertices', dict(stats))

    stats = Counter()
    for n in range(6):
        for rel in sorted({rename(r, p) for r in orders(n) for p in permutations(range(n))}):
            check(n, covers(n, rel), stats)
    assert stats['orders'] == 4474 and stats['local'] and stats['strict repeats']
    print('labelled orders through five vertices', dict(stats))

    stats = Counter()
    for left, right in ((3, 3), (3, 4), (4, 4)):
        n = left + right
        arcs = {(i, j) for i in range(left) for j in range(left, n)}
        check(n, arcs, stats)
        check(n, {(n-1-j, n-1-i) for i, j in arcs}, stats)
    assert stats['rejections'] == 8
    print('complete bipartite orders', dict(stats))
