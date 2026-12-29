"""Recognize the private-pair promise among labelled orders of height at most two.

Search the original lists without using the pairs. Compare all winners with
expanded permutations of the transitive closure, including inputs where
the cross graph omits or contains a transitive shortcut.
"""

from collections import Counter
from functools import cache
from itertools import permutations, product


def height_two(n):
    # The vertices with positive outdegree uniquely specify the lower side.
    for mask in range(1 << n):
        lower = [x for x in range(n) if mask >> x & 1]
        upper = [x for x in range(n) if not mask >> x & 1]
        for rows in product(range(1, 1 << len(upper)), repeat=len(lower)):
            yield {(x, y) for x, row in zip(lower, rows)
                   for j, y in enumerate(upper) if row >> j & 1}


def literal_optima(n, order):
    pred = [0] * n
    for x, y in order:
        pred[y] |= 1 << x
    best, winners = n, set()

    def visit(left, prefix, jumps):
        nonlocal best
        if jumps > best:
            return
        if not left:
            if jumps < best:
                best = jumps
                winners.clear()
            winners.add(prefix)
            return
        for y in range(n):
            if left >> y & 1 and not pred[y] & left:
                jump = bool(prefix) and (prefix[-1], y) not in order
                visit(left ^ (1 << y), prefix + (y,), jumps + jump)

    visit((1 << n) - 1, (), 0)
    assert winners
    return best, winners


def treewidth(n, edges):
    """Minimize the largest later neighborhood over all elimination orders."""
    graph = [0] * n
    for x, y in edges:
        graph[x] |= 1 << y
        graph[y] |= 1 << x

    @cache
    def width(rows):
        # Discard isolated vertices. The empty graph has width zero.
        choices = sorted((ns.bit_count(), x) for x, ns in enumerate(rows) if ns)
        if not choices:
            return 0
        best = n
        for degree, x in choices:
            if degree >= best:
                break
            rest = list(rows)
            rest[x] = 0
            for y, ns in enumerate(rows):
                if ns >> x & 1:
                    rest[y] = (ns | rows[x]) & ~((1 << x) | (1 << y))
            best = min(best, max(degree, width(tuple(rest))))
        return best

    answer = width(tuple(graph))
    width.cache_clear()
    return answer


def check(n, order, stats):
    jumps, winners = literal_optima(n, order)
    private = {(x, x+1) for x in range(0, n, 2)}
    known = all(private <= order.intersection(zip(w, w[1:])) for w in winners)
    stats['orders'] += 1
    if n % 2 or not private <= order:
        assert not known
        stats['odd' if n % 2 else 'missing private'] += 1
        return

    m = n // 2
    assert all(x % 2 == 0 and y % 2 == 1 for x, y in order)
    cross = {(x//2, y//2) for x, y in order - private}
    closure = cross.copy()
    for k in range(m):
        closure |= {(i, j) for i in range(m) for j in range(m)
                    if (i, k) in closure and (k, j) in closure}
    cyclic = any((i, i) in closure for i in range(m))
    assert known == (not cyclic)
    if cyclic:
        assert jumps > m - 1
        stats['cyclic'] += 1
        return

    covers = {(i, j) for i, j in closure
              if not any((i, k) in closure and (k, j) in closure for k in range(m))}
    assert covers <= cross <= closure
    assert {(2*i, 2*j+1) for i, j in cross} | private == order
    short = {p for p in permutations(range(m))
             if all(p.index(i) < p.index(j) for i, j in closure)}
    expanded = {tuple(v for i in p for v in (2*i, 2*i+1)) for p in short}
    assert jumps == max(0, m - 1) and len(winners) == len(short)
    assert winners == expanded
    assert {tuple(v//2 for v in w[::2]) for w in winners} == short
    small, large = treewidth(m, covers), treewidth(n, order)
    assert small <= large
    stats['known pairs'] += 1
    stats['optimal lists'] += len(winners)
    stats['strict width drop'] += small < large
    stats['retained shortcut'] += bool(cross - covers)
    stats['added by closure'] += bool(closure - cross)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    stats = Counter()
    for n in range(7):
        for order in height_two(n):
            check(n, order, stats)
    assert stats['known pairs'] == 1 + 1 + 3 + 25
    assert all(stats[k] for k in ('odd', 'missing private', 'cyclic',
                                  'retained shortcut', 'added by closure'))
    print('all height-at-most-two orders through six vertices', dict(sorted(stats.items())))

    stats = Counter()
    private = {(2*i, 2*i+1) for i in range(4)}
    arcs = [(2*i, 2*j+1) for i, j in permutations(range(4), 2)]
    for mask in range(1 << len(arcs)):
        check(8, private | {a for i, a in enumerate(arcs) if mask >> i & 1}, stats)
    assert stats['known pairs'] == 543 and stats['orders'] == 4096
    # Each fixed pair permutation allows any subset of the six forward arcs.
    assert stats['optimal lists'] == 24 * 2**6
    print('all cross graphs on four private pairs', dict(sorted(stats.items())))
