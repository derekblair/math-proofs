"""The centroid of a marked layout, the covered cut and the branching.

Three finite checks accompany the three Lean modules of tranche 95.

Part one enumerates every binary tree with one to six leaves and every
assignment of one to six marked names to its leaves. The descent of the
guide search moves into a child holding more than half of the marks. It
stops at a node whose upper side and children each hold at most half of
the marks. With ``4t+1`` marks a fork centroid is never the root, one of
its three branches has at least ``t+1`` marks and at most ``2t``, and
the edge into that branch has at most ``3t`` marks on the near side. A
leaf centroid keeps at most ``2t`` marks above it and at least ``2t+1``
inside it.

Part two takes all labelled graphs through four vertices and all regions
with all covers. The cover guards the crossing edges exactly when no path
through its complement joins a name of one open side to a name of the
other.

Part three takes all labelled graphs through four vertices, all sets of
protected marks and all deletion sets. Whenever the deletion set solves
the second test at some budget, every connected set of ``p+1`` vertices
through a protected mark loses an unprotected member to the deletion.
"""

from collections import Counter
from itertools import combinations
from jump_width_holes_replay import adjacency, components
from jump_width_profiles_replay import bits, subsets


def trees(k):
    """Every binary tree with ``k`` leaves, as nested (left, right) pairs."""
    if k == 1:
        yield None
        return
    for i in range(1, k):
        for left in trees(i):
            for right in trees(k-i):
                yield (left, right)


def mark_tree(tree, assignment, index):
    """Attach the mask of every node; ``index`` numbers the leaves in order.

    A node is ``(kind, mask, left, right)`` with both children ``None`` at a leaf.
    """
    if tree is None:
        block = assignment[index]
        return ('leaf', block, None, None), index + 1
    left, index = mark_tree(tree[0], assignment, index)
    right, index = mark_tree(tree[1], assignment, index)
    return ('fork', left[1] | right[1], left, right), index


def descend(node, total):
    """Move into a child with more than half of the marks while one exists."""
    while node[0] == 'fork' and any(child[1].bit_count()*2 > total
                                    for child in (node[2], node[3])):
        node = node[2] if node[2][1].bit_count()*2 > total else node[3]
    return node


def centroid_checks(m, stats):
    """Every tree with one to six leaves and every assignment of ``m`` marks."""
    full = (1 << m) - 1
    for k in range(1, min(m, 6) + 1):
        for shape in trees(k):
            # Every assignment of the m marks to the k leaves, leaves in order.
            for code in range(k**m):
                blocks = [0]*k
                for v in range(m):
                    blocks[code // k**v % k] |= 1 << v
                root, used = mark_tree(shape, blocks, 0)
                assert used == k
                assert root[1] == full
                node = descend(root, m)
                assert (full & ~node[1]).bit_count()*2 <= m
                if node[0] == 'fork':
                    for child in (node[2], node[3]):
                        assert child[1].bit_count()*2 <= m
                stats['trees'] += 1
                stats['fork centroids' if node[0] == 'fork' else 'leaf centroids'] += 1
                if m % 4 == 1:
                    t = (m-1) // 4
                    if node[0] == 'fork':
                        assert node is not root
                        sides = (node[2][1], node[3][1], full & ~node[1])
                        heavy = [s for s in sides if s.bit_count() >= t+1]
                        assert heavy
                        for s in heavy:
                            assert s.bit_count() <= 2*t
                            assert (full & ~s).bit_count() <= 3*t
                            stats['balanced edges'] += 1
                    else:
                        above = full & ~node[1]
                        assert above.bit_count() <= 2*t <= node[1].bit_count() - 1
                        stats['leaf choices'] += 1


def guard(adj, n, region, cover):
    inside = region & ~cover
    outside = ((1 << n) - 1) & ~region & ~cover
    for u in bits(inside):
        if adj[u] & outside:
            return False
    return True


def reach(adj, start, allowed):
    part = 0
    todo = start
    while todo:
        v = todo & -todo
        todo ^= v
        if not part & v:
            part |= v
            todo |= adj[v] & allowed & ~part
    return part


def cover_checks(stats):
    """All labelled graphs through four vertices, regions and covers."""
    for n in range(1, 5):
        edges = list(combinations(range(n), 2))
        for code in range(1 << len(edges)):
            adj = adjacency(n, [e for i, e in enumerate(edges) if code >> i & 1])
            full = (1 << n) - 1
            for region in subsets(full, 0):
                for cover in subsets(full, 0):
                    guarded = guard(adj, n, region, cover)
                    allowed = full & ~cover
                    joined = False
                    for a in bits(region & allowed):
                        part = reach(adj, a, allowed)
                        if part & ~region:
                            joined = True
                            break
                    assert guarded == (not joined)
                    stats['covers' if guarded else 'open cuts'] += 1
                    if guarded:
                        stats['separated sides'] += (region & allowed).bit_count() * \
                            ((full & ~region) & allowed).bit_count()


def spread_checks(adj, n, protected, deletion, p):
    """Every connected set of ``p+1`` vertices through a protected mark."""
    for y in bits(protected):
        for rest in combinations([v for v in bits((1 << n) - 1) if v != y], p):
            block = y
            for v in rest:
                block |= v
            parts = list(components(adj, block))
            if len(parts) == 1:
                yield y, block


def branch_checks(stats):
    """All labelled graphs through four vertices, marks and deletion sets."""
    for n in range(1, 5):
        edges = list(combinations(range(n), 2))
        for code in range(1 << len(edges)):
            adj = adjacency(n, [e for i, e in enumerate(edges) if code >> i & 1])
            full = (1 << n) - 1
            for protected in subsets(full, 0):
                for deletion in subsets(full, 0):
                    if protected & deletion:
                        continue
                    allowed = full & ~deletion
                    sizes = {}
                    for y in bits(protected):
                        sizes[y] = reach(adj, y, allowed).bit_count()
                    for p in range(n):
                        if any(s > p for s in sizes.values()):
                            continue
                        stats['solutions'] += 1
                        for y, block in spread_checks(adj, n, protected, deletion, p):
                            assert block & ~protected & deletion
                            stats['spread sets'] += 1


def main():
    stats = Counter()
    for m in range(1, 7):
        centroid_checks(m, stats)
    assert stats['fork centroids'] and stats['leaf centroids'] and stats['balanced edges']
    assert stats['leaf choices']
    print('marked trees through six names', dict(sorted(stats.items())))
    stats = Counter()
    cover_checks(stats)
    assert stats['covers'] and stats['open cuts'] and stats['separated sides']
    print('covered cuts through four vertices', dict(sorted(stats.items())))
    stats = Counter()
    branch_checks(stats)
    assert stats['solutions'] and stats['spread sets']
    print('branching through four vertices', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
