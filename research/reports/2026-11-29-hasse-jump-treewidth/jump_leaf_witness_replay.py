"""Reconstruct all three trees of a leaf receipt and check their relations.

Compare every key with the separate set-valued segment algorithm. Check
the actual trees without using the predecessor choices or rerunning the
table at the nodes of a witness.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product

from jump_leaf_guide_replay import allows, check, hidden, row_key
from jump_leaf_segment_replay import tables
from jump_width_holes_replay import adjacency
from jump_width_profiles_replay import subsets


# A target is (mask, load) or (mask, load, left, right).
PAD = (0, 0)


def reader(vertices, edges, boundary, cap):
    branches = hidden(vertices, edges, cap)
    small = [b for b in subsets(vertices, 0) if b.bit_count() <= cap]

    def close(book, step):
        while True:
            # Old receipts take precedence over any later derivation.
            more = step(book) | book
            assert len(more) <= 3**vertices.bit_count()
            if len(more) == len(book):
                return book
            book = more

    def hang(book):
        out = {}
        for b, seen in sorted(book, key=row_key):
            expanded, retained, tree = book[b, seen]
            assert allows(edges, b, b, seen)
            for (root, extra), h in branches.items():
                if (seen | boundary) & extra & ~b or not allows(edges, b, root, extra):
                    continue
                out.setdefault((b, seen | extra), (expanded, retained, (b, tree, h)))
        return out

    @cache
    def trace(s):
        mask, load = s[:2]
        bags = [b for b in small if b & boundary == mask and (b & ~boundary).bit_count() <= load]
        if len(s) == 2:
            return close({(b, b): (s, (b,), (b,)) for b in bags}, hang)

        def merge(left, right):
            out = {}
            for b in bags:
                ls = [r for r in sorted(left, key=row_key) if allows(edges, b, *r)]
                rs = [r for r in sorted(right, key=row_key) if allows(edges, b, *r)]
                for l, r in product(ls, rs):
                    key = b, b | l[1] | r[1]
                    if l[1] & r[1] & ~b or key in out:
                        continue
                    a, x, p = left[l]
                    c, y, q = right[r]
                    out[key] = (mask, load, a, c), (b, x, y), (b, p, q)
            return close(out, hang)

        base = merge(trace(s[2]), trace(s[3]))
        return close(base, lambda book: merge(book, trace(PAD)))

    return trace


def names(tree):
    return tree[0] if len(tree) == 1 else tree[0] | names(tree[1]) | names(tree[2])


def grafts(retained, whole, boundary):
    if retained == whole:
        return True
    if retained[0] != whole[0] or len(whole) == 1:
        return False
    if len(retained) == 3 and all(grafts(retained[i], whole[i], boundary) for i in (1, 2)):
        return True
    return not names(whole[2]) & boundary & ~whole[0] and grafts(retained, whole[1], boundary)


def actual(tree, boundary):
    bag = tree[0]
    return (bag & boundary, (bag & ~boundary).bit_count()) + tuple(
        actual(t, boundary) for t in tree[1:])


def aligned(a, s, mode):
    """Recognize Expansion, pointwise Fits, or two-sided Raises."""
    if len(a) != len(s) or a[0] != s[0] or a[1] > s[1]:
        return False
    if mode == 'expand' and a[1] != s[1]:
        return False
    if len(s) == 2 or all(aligned(a[i], s[i], mode) for i in (2, 3)):
        return True
    if mode != 'fit' and a[3] == PAD and aligned(a[2], s, mode):
        return True
    return mode == 'raise' and s[3] == PAD and aligned(a, s[2], mode)


def trials(n, pairs, boundary, cap, stats):
    vertices = (1 << n)-1
    edges = frozenset((1 << x) | (1 << y) for x, y in pairs)
    trace = reader(vertices, edges, boundary, cap)
    tip, segment = tables(adjacency(n, pairs), boundary, cap)

    @cache
    def oracle(s):
        if len(s) == 2:
            return tip(*s)
        return segment(s[0], (s[1],), oracle(s[2]), oracle(s[3]))

    def test(s):
        book = trace(s)
        expected = oracle(s)
        assert book.keys() == expected, (n, pairs, boundary, cap, s, book.keys() ^ expected)
        stats['targets'] += 1
        stats['empty tables'] += int(not book)
        for (b, seen), (expanded, retained, tree) in book.items():
            assert b == tree[0] == retained[0] and not seen & ~vertices
            assert aligned(expanded, s, 'expand')
            loads = actual(retained, boundary)
            assert aligned(loads, expanded, 'fit') and aligned(loads, s, 'raise')
            assert grafts(retained, tree, boundary)
            assert names(retained) & boundary == seen & boundary
            check(retained, names(retained), (), cap)
            required = edges if seen == vertices else [e for e in edges if e & seen & ~b]
            check(tree, seen, required, cap)
            stats['complete rows' if seen == vertices else 'partial rows'] += 1
            stats['with repetitions'] += int(expanded != s)
            stats['with grafts'] += int(retained != tree)
            stats['both'] += int(expanded != s and retained != tree)

        # Prescribed-root lookup and the unrestricted first complete row.
        roots = {b for b, seen in expected if seen == vertices}
        for b in subsets(vertices, 0):
            assert (book.get((b, vertices)) is not None) == (b in roots)
            stats['root lookups'] += 1
        selected = next((book[v] for v in sorted(book, key=row_key) if v[1] == vertices), None)
        assert (selected is not None) == bool(roots)
        if selected is not None:
            assert selected[2][0] in roots
            stats['acceptances'] += 1
        elif book:
            stats['partial only'] += 1
        return book

    return test


def main():
    stats = Counter()
    for n in range(4):
        all_pairs = list(combinations(range(n), 2))
        for code in range(1 << len(all_pairs)):
            pairs = [e for i, e in enumerate(all_pairs) if code >> i & 1]
            stats['graphs'] += 1
            for boundary in subsets((1 << n)-1, 0):
                labels = list(product(subsets(boundary, 0), range(2)))
                for cap in (1, 2, 3):
                    test = trials(n, pairs, boundary, cap, stats)
                    for label in labels:
                        test(label)
                    for top, left, right in product(labels, repeat=3):
                        test((*top, left, right))
    assert all(stats[x] for x in ('empty tables', 'partial only', 'acceptances', 'with grafts'))
    print('all tips and forks with loads zero or one through three vertices', dict(sorted(stats.items())))

    stats = Counter()
    assert trials(0, [], 0, 1, stats)(PAD) == {(0, 0): (PAD, (0,), (0,))}
    assert not trials(2, [], 1, 2, stats)((2, 0))  # wrong boundary mask
    assert not trials(2, [], 3, 1, stats)((3, 0))  # bag too wide
    assert not trials(2, [(0, 1)], 3, 1, stats)((0, 0, (1, 0), (2, 0)))
    # The internal edges of this path force more than one copy of the
    # intervening empty mask. A sixth isolated name can hang off padding
    # or occupy the extra private slot at the root on a new copy.
    path = [(0, 2), (2, 3), (3, 4), (4, 1)]
    s = (1, 1, (0, 2, (2, 1), PAD), PAD)
    for n in (5, 6):
        table = trials(n, path, 3, 2, stats)(s)
        complete = {b: p for (b, seen), p in table.items() if seen == (1 << n)-1}
        assert set(complete) == ({1, 5} if n == 5 else {1, 5, 33})
        assert all(expanded != s for expanded, _, _ in complete.values())
        if n == 6:
            assert complete[5][1][2] == (0,) and complete[5][2][2] != (0,)
    assert stats['both']
    print('empty, failures and forced repetitions', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
