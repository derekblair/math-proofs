"""Read leaf receipts from forced messages and a component directory.

The search stores one exposing bag per positive directory key and one
predecessor pair per attainable fork bag. Only the test harness enumerates
unions and runs the independent wide-table comparison.
"""

from collections import Counter, namedtuple
from functools import cache
from itertools import combinations, product

from jump_leaf_guide_replay import check, hidden
from jump_leaf_segment_replay import tables
from jump_leaf_witness_replay import PAD, actual, aligned, grafts, names
from jump_width_holes_replay import adjacency, components, neighbourhood
from jump_width_profiles_replay import bits, subsets


def choices(pool, limit):
    for size in range(min(limit, pool.bit_count()), -1, -1):
        for vertices in combinations(bits(pool), size):
            yield sum(vertices)


def allows(adj, parent, child, seen):
    return not parent & seen & ~child and not neighbourhood(adj, seen & ~parent) & ~seen


def directory(adj, cap):
    vertices = sum(adj)
    parts = {b: tuple(components(adj, vertices ^ b)) for b in choices(vertices, cap)}
    exposed = {}

    def query(b, seen):
        return (b in parts and not b & ~seen and not seen & ~vertices and
                all(not c & seen or (not c & ~seen and (b, c) in exposed) for c in parts[b]))

    for depth in range(1, len(adj)+1):
        new = {}
        for b, pieces in parts.items():
            for c in pieces:
                if (b, c) in exposed:
                    continue
                for d in parts:
                    if (d & c and not d & ~(b | c) and allows(adj, b, d, d | c)
                            and query(d, d | c)):
                        new[b, c] = depth, d
                        break
        if not new:
            break
        exposed.update(new)
    assert len(exposed) <= len(adj) * len(parts)

    def build(b, seen, limit=len(adj)):
        assert query(b, seen)
        tree, forks = (b,), 0
        for c in parts[b]:
            if c & seen:
                depth, d = exposed[b, c]
                assert 0 < depth <= limit and (c & ~d).bit_count() < c.bit_count()
                child, count = build(d, d | c, depth-1)
                tree = b, tree, child
                forks += 1 + count
        assert forks <= (seen & ~b).bit_count()
        return tree, forks

    return parts, query, build


Message = namedtuple('Message', 'label bag forced pair')


def clip(tree, keep):
    return (tree[0] & keep,) + tuple(clip(child, keep) for child in tree[1:])


def reader(adj, boundary, cap, stats):
    vertices = sum(adj)
    parts, query, build = directory(adj, cap)

    def spread(b, seeds):
        return sum(c for c in parts[b] if c & seeds)

    def accepts(m, seen):
        extra = seen & ~m.forced
        return (not m.forced & ~seen and not extra & boundary and query(m.bag, m.bag | extra))

    def side(parent, book):
        for m in book.values():
            seen = m.forced | spread(parent, m.forced)
            if accepts(m, seen) and allows(adj, parent, m.bag, seen):
                yield m, seen

    @cache
    def scan(s):
        mask, load = s[:2]
        if mask & ~(vertices & boundary):
            return {}
        limit = min(load, cap-mask.bit_count())
        bags = [mask | w for w in choices(vertices & ~boundary, limit)]
        if len(s) == 2:
            return {b: Message(s, b, b, ()) for b in bags}

        # Each further copy reads the preceding frontier. The first pair
        # to reach a bag is kept even when later rounds offer other pairs.
        left, right = scan(s[2]), scan(s[3])
        book = {}
        while left and right:
            fresh = {}
            for b in bags:
                if b in book:
                    continue
                for x, y in product(side(b, left), side(b, right)):
                    if not x[1] & y[1] & ~b:
                        forced = b | spread(b, (x[1] | y[1]) & boundary)
                        fresh[b] = Message(s[:2], b, forced, (x, y))
                        break
            book.update(fresh)
            assert len(book) <= len(bags)
            left, right = fresh, scan(PAD)
        return book

    def read(m, seen):
        if m is None or not accepts(m, seen):
            return None
        b = m.bag
        if m.pair:
            (x, a), (y, c) = m.pair
            u, l, p = read(x, a)
            v, r, q = read(y, c)
            expanded = (*m.label, u, v)
            retained = clip((b, l, r), m.forced)
            tree = clip((b, p, q), m.forced)
            stats['clipped joins'] += int(bool((a | c) & ~m.forced))
            stats['extended children'] += int(a != x.forced) + int(c != y.forced)
        else:
            expanded, retained, tree = m.label, (b,), (b,)
        if seen != m.forced:
            branch, forks = build(b, b | (seen & ~m.forced))
            tree = b, tree, branch
            stats['directory grafts'] += 1
            stats['directory forks'] += forks
        return expanded, retained, tree

    return scan, read


def check_receipt(s, b, seen, receipt, vertices, edges, boundary, cap):
    expanded, retained, tree = receipt
    assert b == tree[0] == retained[0]
    assert aligned(expanded, s, 'expand')
    loads = actual(retained, boundary)
    assert aligned(loads, expanded, 'fit') and aligned(loads, s, 'raise')
    assert grafts(retained, tree, boundary)
    assert names(retained) & boundary == seen & boundary
    check(retained, names(retained), (), cap)
    required = edges if seen == vertices else [e for e in edges if e & seen & ~b]
    check(tree, seen, required, cap)


def trials(adj, boundary, cap, stats):
    vertices = sum(adj)
    edges = {x | y for x in adj for y in bits(adj[x])}
    scan, read = reader(adj, boundary, cap, stats)
    tip, segment = tables(adj, boundary, cap)

    @cache
    def direct(s):
        if len(s) == 2:
            return tip(*s)
        return segment(s[0], (s[1],), direct(s[2]), direct(s[3]))

    def test(s):
        book, expected = scan(s), direct(s)
        assert book.keys() == {b for b, _ in expected}
        stats['targets'] += 1
        stats['messages'] += len(book)
        stats['empty'] += int(not book)
        for b in subsets(vertices, 0):
            # Include absent and oversized bags in the root lookup.
            m = book.get(b)
            stats['prescribed roots'] += 1
            for seen in subsets(vertices, 0) if m else [vertices]:
                receipt = read(m, seen)
                assert (receipt is not None) == ((b, seen) in expected), (adj, boundary, cap, s, b, seen)
                if receipt is None:
                    continue
                check_receipt(s, b, seen, receipt, vertices, edges, boundary, cap)
                expanded, retained, tree = receipt
                stats['complete' if seen == vertices else 'partial'] += 1
                stats['repetitions'] += int(expanded != s)
                stats['repetitions and grafts'] += int(expanded != s and retained != tree)
        return book, read

    return test


def branches():
    """Inspect each accepted unrestricted tree before any clipping."""
    stats = Counter()
    for n in range(5):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            graph = adjacency(n, [e for i, e in enumerate(pairs) if code >> i & 1])
            for vertices in subsets(sum(graph), 0):
                adj = {v: graph[v] & vertices for v in bits(vertices)}
                edges = frozenset(x | y for x in adj for y in bits(adj[x]))
                for cap in (1, 2, 3):
                    expected = hidden(vertices, edges, cap)
                    _, query, build = directory(adj, cap)
                    for b, seen in product(subsets(vertices, 0), repeat=2):
                        stats['queries'] += 1
                        assert query(b, seen) == ((b, seen) in expected)
                        if query(b, seen):
                            tree, forks = build(b, seen)
                            assert tree[0] == b
                            check(tree, seen, [e for e in edges if e & seen & ~b], cap)
                            stats['trees'] += 1
                            stats['forks'] += forks
                            stats['tight nonzero'] += int(0 < forks == (seen & ~b).bit_count())
                    hidden.cache_clear()
    assert stats['tight nonzero']
    print('unrestricted trees on induced subsets through four names', dict(sorted(stats.items())))


def long_path():
    # Only the small-bag computation runs here.
    n = 24
    adj = adjacency(n, ((i, i+1) for i in range(n-1)))
    edges = {3 << i for i in range(n-1)}
    vertices, b = sum(adj), 1 << (n//2)
    forced = 2*b-1
    s = (0, 2, (1, 1), PAD)
    scan, read = reader(adj, 1, 2, Counter())
    book = scan(s)
    assert book[b].forced == forced
    for seen in (forced, vertices):
        receipt = read(book[b], seen)
        check_receipt(s, b, seen, receipt, vertices, edges, 1, 2)
        expanded, retained, tree = receipt
        assert expanded != s and (retained != tree) == (seen != forced)
    assert read(book[b], forced | (2*b)) is None
    print('24-name path with no wide table, messages', len(book))


def main():
    branches()
    stats = Counter()
    for n in range(4):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            adj = adjacency(n, [e for i, e in enumerate(pairs) if code >> i & 1])
            for boundary in subsets(sum(adj), 0):
                labels = list(product(subsets(boundary, 0), range(2)))
                for cap in (1, 2, 3):
                    test = trials(adj, boundary, cap, stats)
                    for label in labels:
                        test(label)
                    for top, left, right in product(labels, repeat=3):
                        test((*top, left, right))
    assert all(stats[k] for k in ('empty', 'partial', 'complete', 'clipped joins', 'extended children'))
    print('all tips and forks with loads zero or one through three names', dict(sorted(stats.items())))

    stats = Counter()
    for n in range(5, 9):
        adj = adjacency(n, ((i, i+1) for i in range(n-1)))
        test = trials(adj, 1, 2, stats)
        s = (0, 2, (1, 1), PAD)
        book, read = test(s)
        assert book[4].forced == 7
        restored = {f for f in subsets(sum(adj), 0) if read(book[4], f) is not None}
        assert restored == {7, sum(adj)}
        for f in restored:
            expanded, retained, tree = read(book[4], f)
            assert expanded != s and (retained != tree) == (f != 7)
        assert not test((2, 1))[0]  # mask outside the boundary
        test((1, 1, s, PAD))
    assert stats['repetitions and grafts']
    print('prescribed path root, invalid masks and nested forks', dict(sorted(stats.items())))
    long_path()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
