"""The guide search: its two tests, its budget, its deletion tree and its calls.

Finite checks for the five Lean modules of tranche 96.

Part one takes all labelled graphs through five vertices, every layout of the
vertices into blocks (every partition into blocks and every binary tree over the
blocks) whose forks have covers of size at most ``t``, and every set of ``4t+1``
marks. One of the two tests succeeds in the graph induced on the vertices: the
first test colours the marks into deleted names and two sides of at most ``3t``
marks and separates the sides by a cut off them within the budget, the second
protects ``2t+1`` marks and deletes at most ``t`` names off them so that the
residual component at every protected mark has at most ``p`` vertices, ``p`` the
block size bound.

Part two checks the budget of every successful test: a bag of at most ``5t+1``
names, residual components of at most ``3t`` marks with child boundaries of at
most ``4t`` names, private components of at most ``p`` vertices and the other
components of at most ``2t`` marks with boundaries of at most ``3t`` names.

Part three runs the deletion tree of the second test with a deterministic finder,
which grows a set of ``p+1`` vertices breadth first from the first protected mark
with too large a residual component, on all labelled graphs through five vertices,
all sets of ``2t+1`` protected marks and all budgets at most two. Every returned
set is a solution, every solution of size at most the budget covers a returned
one, and the visited nodes are at most ``(t+1)(p+1)^t``.

Part four runs the guide search as a tree of calls from the empty boundary with
that finder, over every padding of the boundary, on every graph through five
vertices that has a layout with blocks of size at most ``p`` and, once per graph
with a layout, through six vertices at budget one with single blocks and at
budget zero with blocks of three names. Every call succeeds, the nonterminal
calls of a tree are at most ``|U \\ B|``, every call has at most ``|U|`` children
and every child is on a strictly smaller set.
"""

from collections import Counter
from itertools import combinations
from jump_width_holes_replay import adjacency, components
from jump_width_profiles_replay import bits
from jump_guide_centroid_replay import trees


def all_subsets(mask):
    """Every subset of ``mask``, including the empty set."""
    part = mask
    while True:
        yield part
        if not part:
            return
        part = (part - 1) & mask


def partitions(vertices, cap):
    """Every partition of ``vertices`` into blocks of at most ``cap`` names."""
    if not vertices:
        yield []
        return
    first, rest = vertices[0], vertices[1:]
    for k in range(min(cap, len(vertices)), 0, -1):
        for others in combinations(rest, k - 1):
            block = (first,) + others
            left = [v for v in rest if v not in others]
            for tail in partitions(left, cap):
                yield [block] + tail


def guards(adj, region, cover):
    """``cover`` guards ``region``: every crossing edge has an end in it."""
    inside = region & ~cover
    for v in bits(inside):
        if adj[v] & ~region & ~cover:
            return False
    return True


def thin(adj, region, t, n):
    """Some set of at most ``t`` names guards ``region``."""
    for size in range(min(t, n) + 1):
        for chosen in combinations(range(n), size):
            cover = 0
            for v in chosen:
                cover |= 1 << v
            if guards(adj, region, cover):
                return True
    return False


def build(adj, tree, blocks, t, n):
    """The regions of a layout tree, or ``None`` when a fork side is not thin."""
    if tree is None:
        return blocks[0]
    left_count = leaf_count(tree[0])
    left = build(adj, tree[0], blocks[:left_count], t, n)
    right = build(adj, tree[1], blocks[left_count:], t, n)
    if left is None or right is None or not thin(adj, left, t, n) \
            or not thin(adj, right, t, n):
        return None
    return left | right


def leaf_count(tree):
    return 1 if tree is None else leaf_count(tree[0]) + leaf_count(tree[1])


def layouts(adj, n, t, p):
    """Every layout tree with blocks of size at most ``p`` and covers of size at
    most ``t``; yields ``(tree, blocks)`` with the tree over the blocks."""
    for blocks in partitions(list(range(n)), p):
        k = len(blocks)
        masks = [sum(1 << v for v in block) for block in blocks]
        for tree in trees(k):
            if build(adj, tree, masks, t, n) is not None:
                yield tree, masks


def induced(adj, region):
    return {v: adj[v] & region for v in adj}


def side(adj, allowed, v):
    """The residual component of ``v`` through ``allowed``."""
    part = todo = v
    while todo:
        u = todo & -todo
        todo ^= u
        new = adj[u] & allowed & ~part
        part |= new
        todo |= new
    return part


def separated(adj, allowed, a, b):
    """No component of ``allowed`` meets both ``a`` and ``b``."""
    for part in components(adj, allowed):
        if part & a and part & b:
            return False
    return True


def first_test(adj, region, marks, t, full):
    """A colouring and a cut of the first test, or ``None``."""
    graph = induced(adj, region)
    allowed_all = region
    for cut in all_subsets(full):
        if cut.bit_count() > t:
            continue
        for deleted in all_subsets(marks):
            if (deleted | cut).bit_count() > t:
                continue
            rest = marks & ~deleted
            for a in all_subsets(rest):
                b = rest & ~a
                if a.bit_count() > 3*t or b.bit_count() > 3*t or a & cut or b & cut:
                    continue
                if separated(graph, allowed_all & ~(deleted | cut), a, b):
                    return deleted, a, b, cut
    return None


def second_test(adj, region, marks, t, p, full):
    """Protected marks and a deletion set of the second test, or ``None``."""
    graph = induced(adj, region)
    for y in all_subsets(marks):
        if y.bit_count() != 2*t+1:
            continue
        for deletion in all_subsets(full):
            if deletion.bit_count() > t or deletion & y:
                continue
            allowed = region & ~deletion
            if all(side(graph, allowed, v).bit_count() <= p for v in bits(y)):
                return y, deletion
    return None


def private(adj, region, deletion, y, p):
    """The residual components meeting ``y`` have at most ``p`` vertices."""
    graph = induced(adj, region)
    allowed = region & ~deletion
    return all(side(graph, allowed, v).bit_count() <= p for v in bits(y))


def run_tests(adj, n, t, p, stats):
    """Every layout and every set of marks: one test succeeds and its budget holds."""
    full = (1 << n) - 1
    for tree, blocks in layouts(adj, n, t, p):
        for marks in all_subsets(full):
            if marks.bit_count() != 4*t+1:
                continue
            stats['instances'] += 1
            graph = induced(adj, full)
            first = first_test(adj, full, marks, t, full)
            second = second_test(adj, full, marks, t, p, full)
            assert first is not None or second is not None
            if first is not None:
                stats['first'] += 1
                deleted, a, b, cut = first
                deletion = deleted | cut
                assert deletion.bit_count() <= t
                assert (marks | deletion).bit_count() <= 5*t+1
                for part in components(graph, full & ~deletion):
                    assert (part & marks).bit_count() <= 3*t
                    assert ((part & marks) | deletion).bit_count() <= 4*t
                    stats['first components'] += 1
            if second is not None:
                stats['second'] += 1
                y, deletion = second
                assert y.bit_count() == 2*t+1 and deletion.bit_count() <= t
                assert not y & deletion and (marks | deletion).bit_count() <= 5*t+1
                for part in components(graph, full & ~deletion):
                    if part & y:
                        assert part.bit_count() <= p
                        stats['private components'] += 1
                    else:
                        assert (part & marks).bit_count() <= 2*t
                        assert ((part & marks) | deletion).bit_count() <= 3*t
                        stats['other components'] += 1


def grow(adj, allowed, start, size):
    """A set of ``size`` vertices grown from ``start`` inside ``allowed``, one
    neighbour of the set at a time."""
    block = start
    todo = adj[start] & allowed
    while block.bit_count() < size:
        assert todo
        v = todo & -todo
        todo ^= v
        if not block & v:
            block |= v
            todo |= adj[v] & allowed & ~block
    return block


def find(adj, y, p, deletion):
    """The deterministic finder of the deletion tree."""
    allowed = (1 << len(adj)) - 1
    allowed &= ~deletion
    for v in bits(y):
        if not deletion & v:
            part = side(adj, allowed, v)
            if part.bit_count() > p:
                grown = grow(adj, part, v, p+1)
                assert grown.bit_count() == p+1
                return grown & ~y
    return None


def search(adj, y, p, k, deletion, visits):
    """The candidates of the deletion tree, counting visits."""
    visits[0] += 1
    report = find(adj, y, p, deletion)
    if report is None or k == 0:
        return {deletion} if report is None else set()
    found = set()
    for v in bits(report):
        if not deletion & v:
            found |= search(adj, y, p, k-1, deletion | v, visits)
    return found


def solution(adj, y, deletion, p):
    full = (1 << len(adj)) - 1
    return not y & deletion and all(side(adj, full & ~deletion, v).bit_count() <= p
                                    for v in bits(y))


def deletion_checks(stats):
    """Soundness, completeness and the node bound of the deletion tree."""
    for n in range(1, 6):
        edges = list(combinations(range(n), 2))
        full = (1 << n) - 1
        for code in range(1 << len(edges)):
            adj = adjacency(n, [e for i, e in enumerate(edges) if code >> i & 1])
            for y in all_subsets(full):
                for t in range(3):
                    if y.bit_count() != 2*t+1:
                        continue
                    for p in range(n):
                        visits = [0]
                        found = search(adj, y, p, t, 0, visits)
                        assert visits[0] <= (t+1)*(p+1)**t and len(found) <= (p+1)**t
                        stats['trees'] += 1
                        for deletion in found:
                            assert solution(adj, y, deletion, p)
                            stats['returned'] += 1
                        for deletion in all_subsets(full):
                            if deletion.bit_count() > t or not solution(adj, y, deletion, p):
                                continue
                            assert any(kept <= deletion for kept in found)
                            stats['covered'] += 1


def calls(adj, n, region, boundary, t, p, stats):
    """Run the search as a tree of calls for every padding of the boundary; returns
    the largest number of nonterminal calls over the paddings."""
    full = (1 << n) - 1
    if region.bit_count() <= 4*t+1:
        stats['terminal calls'] += 1
        return 0
    stats['nonterminal calls'] += 1
    best = 1
    for padding in combinations(bits(region & ~boundary), 4*t+1-boundary.bit_count()):
        marks = boundary
        for v in padding:
            marks |= v
        first = first_test(adj, region, marks, t, full)
        count = 1
        if first is not None:
            deleted, _, _, cut = first
            deletion = (deleted | cut) & region
            y = 0
        else:
            second = second_test(adj, region, marks, t, p, full)
            assert second is not None
            y, deletion = second
            deletion &= region
        assert deletion.bit_count() <= t
        graph = induced(adj, region)
        children = 0
        for part in components(graph, region & ~deletion):
            if part & y:
                assert part.bit_count() <= p
                stats['private leaves'] += 1
                continue
            assert ((part & marks) | deletion).bit_count() <= 4*t
            child = part | deletion
            assert child.bit_count() < region.bit_count()
            stats['children'] += 1
            children += 1
            count += calls(adj, n, child, (part & marks) | deletion, t, p, stats)
        assert children <= region.bit_count()
        assert count <= (region & ~boundary).bit_count()
        best = max(best, count)
    return best


def call_checks(stats):
    """The search from the empty boundary on every graph with a layout. Through
    five vertices every layout is run. Through six vertices the search does not
    read the layout, so it runs once per graph and parameters with a layout:
    single blocks with covers of one name, and at budget zero blocks of three
    names, where a layout exists exactly when every component has at most three
    vertices."""
    for n in range(1, 7):
        edges = list(combinations(range(n), 2))
        full = (1 << n) - 1
        for code in range(1 << len(edges)):
            adj = adjacency(n, [e for i, e in enumerate(edges) if code >> i & 1])
            for t, p in ((0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3)):
                if n < 6:
                    found = layouts(adj, n, t, p)
                elif (t, p) == (0, 3):
                    found = [None] if all(part.bit_count() <= 3
                                          for part in components(adj, full)) else []
                elif (t, p) == (1, 1):
                    masks = [1 << v for v in range(n)]
                    found = [tree for tree in trees(n)
                             if build(adj, tree, masks, 1, n) is not None]
                    if found:
                        found = [None]
                else:
                    found = []
                for _ in found:
                    stats['layouts'] += 1
                    count = calls(adj, n, full, 0, t, p, stats)
                    assert count <= n


def main():
    stats = Counter()
    for n in range(1, 6):
        edges = list(combinations(range(n), 2))
        for code in range(1 << len(edges)):
            adj = adjacency(n, [e for i, e in enumerate(edges) if code >> i & 1])
            for t in (0, 1):
                for p in (1, 2, 3):
                    run_tests(adj, n, t, p, stats)
    assert stats['instances'] and stats['first'] and stats['second']
    assert stats['first components'] and stats['private components'] and stats['other components']
    print('tests and budget through five vertices', dict(sorted(stats.items())))
    stats = Counter()
    deletion_checks(stats)
    assert stats['trees'] and stats['returned'] and stats['covered']
    print('deletion tree through five vertices', dict(sorted(stats.items())))
    stats = Counter()
    call_checks(stats)
    assert stats['layouts'] and stats['nonterminal calls'] and stats['terminal calls']
    print('calls through six vertices', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
