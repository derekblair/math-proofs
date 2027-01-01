"""The guide recovered from a tree of calls.

Finite checks for the guide and layout recovery of tranche 97.

Part one runs the guide search of tranche 96 as a tree of calls from the empty
boundary, with the first padding of the boundary and the deterministic tests of
that replay. Through five vertices we use the block order of the partition
generator and all binary tree shapes on that order. At six vertices we take
one case per graph with a layout found at budget one in singleton order, and
one for each graph with components of size at most three at budget zero. Each
tree confines its leaves: every component it leaves has at most ``p`` vertices
inside the current set. The guide tree is then recovered as in ``Call.recover``:
a terminal call is one leaf with its bag, a nonterminal call is a chain of forks
with the bag ``W ∪ S`` of at most ``5t+1`` names and one child per residual
component of ``S``, the guide tree of the child call or an additional leaf
``D ∪ S``. For every call of every tree the replay checks that the names are the
current set, that the root bag holds the boundary, that every edge of the graph
between two names lies in a bag, that the occurrences are linked (a name of the bag
above a child that occurs in the child lies in the child's bag, and a name of two
children lies in the bag above), that they are connected (an occurrence whose
parent lacks the name is the highest occurrence), that every name has a highest
occurrence, that every node is ordinary or an additional leaf with at most ``p``
private names, and that a child shares exactly its boundary with the bag above.
The replay also partitions the names by their highest occurrences, splitting
ordinary bags into singletons, and checks the crossing covers of that layout.

Part two shows what can go wrong without confinement: dropping a recursed component with more
than ``p`` names off the marks and a bag above the ordinary size as a leaf, which a
tree of calls that does not confine its leaves allows, gives a guide tree that still
covers the edges and links the occurrences but has an additional leaf with more than
``p`` private names. The paths on nine through twelve vertices at budget one with
blocks of one or two names supply examples.

Part three checks the residual components on all labelled graphs through five
vertices with every deletion set: the component of a name off the deletions is a
residual component and contains the name, an edge with both ends off the deletions
has both ends in one residual component, and two residual components that share a
name are equal.
"""

from collections import Counter
from itertools import combinations
from jump_width_holes_replay import adjacency, components
from jump_width_profiles_replay import bits
from jump_guide_search_replay import (all_subsets, layouts, trees, build, induced,
                                      side, first_test, second_test)


def call_tree(adj, n, region, boundary, t, p):
    """The tree of calls for the first padding of the boundary: ``('single', U)`` or
    ``('split', U, marks, deletion, y, children, leaves)`` with one child tree per
    component recursed into and the components left as leaves."""
    full = (1 << n) - 1
    if region.bit_count() <= 4*t+1:
        return ('single', region)
    marks = boundary
    for v in combinations(bits(region & ~boundary), 4*t+1-boundary.bit_count()):
        for w in v:
            marks |= w
        break
    first = first_test(adj, region, marks, t, full)
    if first is not None:
        deleted, _, _, cut = first
        deletion = (deleted | cut) & region
        y = 0
    else:
        second = second_test(adj, region, marks, t, p, full)
        assert second is not None
        y, deletion = second
        deletion &= region
    assert deletion.bit_count() <= t and not deletion & ~region
    graph = induced(adj, region)
    children, leaves = [], []
    for part in components(graph, region & ~deletion):
        if part & y:
            assert part.bit_count() <= p
            leaves.append(part)
            continue
        assert ((part & marks) | deletion).bit_count() <= 4*t
        children.append((part, call_tree(adj, n, part | deletion, (part & marks) | deletion,
                                         t, p)))
    return ('split', region, marks, deletion, y, children, leaves)


def residual(adj, region, deletion):
    """The residual components of the deletion set at the names of the region off it."""
    graph = induced(adj, region)
    allowed = region & ~deletion
    return sorted({side(graph, allowed, v) for v in bits(allowed)})


def recover(adj, tree):
    """The guide tree of a tree of calls, as nested tuples with positions."""
    if tree[0] == 'single':
        return ('tip', tree[1])
    _, region, marks, deletion, y, children, leaves = tree
    bag = marks | deletion
    parts = residual(adj, region, deletion)
    kids = {part: None for part in parts}
    for part, child in children:
        assert kids[part] is None
        kids[part] = recover(adj, child)
    assert sorted(leaves) == [part for part in parts if kids[part] is None]
    for part in parts:
        if kids[part] is None:
            kids[part] = ('tip', part | deletion)
    spine = ('tip', bag)
    for part in reversed(parts):
        spine = ('fork', bag, kids[part], spine)
    return spine


def node_at(tree, path):
    for step in path:
        if tree[0] != 'fork':
            return None
        tree = tree[2 + step]
    return tree


def positions(tree, path=()):
    yield path, tree
    if tree[0] == 'fork':
        yield from positions(tree[2], path + (0,))
        yield from positions(tree[3], path + (1,))


def bag(tree):
    return tree[1]


def names(tree):
    if tree[0] == 'tip':
        return tree[1]
    return tree[1] | names(tree[2]) | names(tree[3])


def subset(a, b):
    return not (a & ~b)


def linked(tree):
    if tree[0] == 'tip':
        return True
    _, above, left, right = tree
    return (linked(left) and linked(right)
            and subset(above & names(left), bag(left))
            and subset(above & names(right), bag(right))
            and subset(names(left) & names(right), above))


def covers(adj, tree):
    """Every edge of the graph between two names of the guide tree lies in a bag."""
    everything = names(tree)
    bags = {bag(sub) for _, sub in positions(tree)}
    for u in bits(everything):
        for v in bits(adj[u] & everything):
            if not any(q & u and q & v for q in bags):
                return False
    return True


def sized(tree, t, p, parent):
    if tree[0] == 'tip':
        return bag(tree).bit_count() <= 5*t+1 or (bag(tree) & ~parent).bit_count() <= p
    return bag(tree).bit_count() <= 5*t+1 and sized(tree[2], t, p, bag(tree)) \
        and sized(tree[3], t, p, bag(tree))


def connected(tree):
    """An occurrence whose parent lacks the name is the highest occurrence."""
    everything = names(tree)
    for x in bits(everything):
        occ = [path for path, sub in positions(tree) if bag(sub) & x]
        for path in occ:
            parent = path[:-1]
            above = bag(node_at(tree, parent)) if parent else bag(tree)
            if above & x:
                continue
            if not all(q[:len(path)] == path for q in occ):
                return False
    return True


def highest(tree):
    """Every name has a highest occurrence: a bag holding it below which every
    occurrence of the name lies."""
    everything = names(tree)
    for x in bits(everything):
        occ = [path for path, sub in positions(tree) if bag(sub) & x]
        top = min(occ, key=len)
        if not all(q[:len(top)] == top for q in occ):
            return False
    return True


def spine_children(tree):
    """The left children along the spine of a recovered guide tree."""
    while tree[0] == 'fork':
        yield tree[2]
        tree = tree[3]


def check_layout(adj, tree, t, p):
    """Recover a binary layout and check each cut in the graph of this call."""
    assert p >= 1
    limit = 5*t+1
    assert bag(tree).bit_count() <= limit
    full = names(tree)
    blocks = []

    def guard(region, cover):
        assert cover.bit_count() <= limit
        assert not (region | cover) & ~full
        for u in bits(region & ~cover):
            assert not adj[u] & full & ~region & ~cover

    def leaf(block, cover):
        assert 0 < block.bit_count() <= p
        guard(block, cover)
        blocks.append(block)
        return block

    def join(left, right, cover):
        # Suppress empty branches. Each nonempty operand is a layout region.
        assert not left & right
        guard(left, cover)
        guard(right, cover)
        guard(left | right, cover)
        return left | right

    def visit(sub, parent):
        here = bag(sub)
        fresh = here & ~parent
        if here.bit_count() > limit:
            assert sub[0] == 'tip'
            return leaf(fresh, parent)
        local = 0
        for v in bits(fresh):
            local = join(local, leaf(v, here), here)
        if sub[0] == 'fork':
            children = join(visit(sub[2], here), visit(sub[3], here), here)
            local = join(local, children, here)
        assert local == names(sub) & ~parent
        guard(local, parent)
        return local

    assert visit(tree, 0) == full
    seen = 0
    for block in blocks:
        assert not seen & block
        seen |= block
    assert seen == full
    # The empty graph uses one empty leaf.
    return blocks if full else [0]


def check_guide(adj, tree, region, boundary, t, p, stats):
    assert names(tree) == region
    assert subset(boundary, region) and subset(boundary, bag(tree))
    assert bag(tree).bit_count() <= 5*t+1
    assert linked(tree) and covers(adj, tree) and sized(tree, t, p, 0) \
        and connected(tree) and highest(tree)
    stats['recovered blocks'] += len(check_layout(adj, tree, t, p))
    stats['guides'] += 1
    for _, sub in positions(tree):
        stats['bags'] += 1
        if sub[0] == 'tip' and bag(sub).bit_count() > 5*t+1:
            stats['oversized leaves'] += 1


def check_tree(adj, tree, boundary, t, p, stats):
    """Recover the guide tree of the call and of every call below it."""
    region = tree[1]
    guide = recover(adj, tree)
    check_guide(adj, guide, region, boundary, t, p, stats)
    if tree[0] == 'split':
        _, region, marks, deletion, y, children, leaves = tree
        above = marks | deletion
        assert subset(boundary, marks) and subset(marks, region)
        assert marks.bit_count() == 4*t+1 and bag(guide) == above
        parts = residual(adj, region, deletion)
        for part, kid in zip(parts, spine_children(guide), strict=True):
            # a child shares exactly its boundary with the bag above
            assert names(kid) == part | deletion
            assert above & names(kid) == ((part & marks) | deletion)
        for part, child in children:
            check_tree(adj, child, (part & marks) | deletion, t, p, stats)


def unconfined(adj, tree, t, p):
    """A tree of calls that leaves a recursed component with more than ``p`` names off
    the marks and a bag above the ordinary size as a leaf, or ``None`` when no call
    has such a component."""
    if tree[0] == 'split':
        _, region, marks, deletion, y, children, leaves = tree
        for i, (part, child) in enumerate(children):
            # the dropped leaf: a bag above the ordinary size with more than ``p``
            # private names, the component off the marks
            if (part | deletion).bit_count() > 5*t+1 and (part & ~marks).bit_count() > p:
                kept = children[:i] + children[i+1:]
                return ('split', region, marks, deletion, y, kept, leaves + [part])
        for part, child in children:
            found = unconfined(adj, child, t, p)
            if found is not None:
                return ('split', region, marks, deletion, y,
                        [(q, found if c is child else c) for q, c in children], leaves)
    return None


def recovery_checks(stats):
    """Recover the guide tree of every call of every tree of calls."""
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
                    tree = call_tree(adj, n, full, 0, t, p)
                    check_tree(adj, tree, 0, t, p, stats)


def residual_checks(stats):
    """The residual components of every deletion set of every graph through five
    vertices."""
    for n in range(1, 6):
        edges = list(combinations(range(n), 2))
        full = (1 << n) - 1
        for code in range(1 << len(edges)):
            adj = adjacency(n, [e for i, e in enumerate(edges) if code >> i & 1])
            for deletion in all_subsets(full):
                allowed = full & ~deletion
                parts = residual(adj, full, deletion)
                stats['deletion sets'] += 1
                for v in bits(allowed):
                    assert side(adj, allowed, v) in parts and side(adj, allowed, v) & v
                for u in bits(allowed):
                    for v in bits(adj[u] & allowed):
                        assert side(adj, allowed, v) == side(adj, allowed, u)
                        stats['oriented edges off the deletions'] += 1
                for a, b in combinations(parts, 2):
                    assert not a & b
                    stats['pairs of components'] += 1


def control_checks(stats):
    """The recovered guide tree of a tree of calls that is not confined: the paths
    on nine through twelve vertices at budget one with blocks of one or two names,
    with one recursed component of more than ``p`` names off the marks and a bag
    above the ordinary size left as a leaf."""
    assert check_layout({}, ('tip', 0), 0, 1) == [0]
    # Integer order would wrongly accept 0b01 as a subset of 0b10.
    assert not subset(1, 2)
    assert not linked(('fork', 2, ('tip', 1), ('tip', 1)))
    gap = ('fork', 2, ('tip', 1), ('tip', 0))
    assert not linked(('fork', 1, gap, ('tip', 0)))
    assert not linked(('fork', 1, ('tip', 0), gap))
    for n in range(9, 13):
        edges = [(i, i+1) for i in range(n-1)]
        adj = adjacency(n, edges)
        for t, p in ((1, 1), (1, 2)):
            tree = call_tree(adj, n, (1 << n) - 1, 0, t, p)
            check_tree(adj, tree, 0, t, p, stats)
            loose = unconfined(adj, tree, t, p)
            if loose is None:
                continue
            stats['unconfined trees'] += 1
            guide = recover(adj, loose)
            assert linked(guide) and covers(adj, guide) and connected(guide)
            assert not sized(guide, t, p, 0)
            stats['dropped leaves'] += 1


def main():
    stats = Counter()
    residual_checks(stats)
    assert stats['oriented edges off the deletions'] and stats['pairs of components']
    print('residual components through five vertices', dict(sorted(stats.items())))
    stats = Counter()
    recovery_checks(stats)
    assert stats['guides'] and stats['oversized leaves']
    print('recovered guide trees through six vertices', dict(sorted(stats.items())))
    stats = Counter()
    control_checks(stats)
    assert stats['unconfined trees'] and stats['dropped leaves']
    print('unconfined trees on paths', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
