"""Replace every guide bag by a decomposition of its completed local graph.

Only intersections on original guide edges are completed. Compare the
spliced output with elimination on that global completion. Separately
construct and check local minor models from full components when both
sides of each adhesion supply enough of them.
"""

from collections import Counter
from functools import cache
from itertools import combinations

from jump_leaf_guide_replay import check, guides, pairs, width
from jump_leaf_small_witness_replay import directory
from jump_leaf_witness_replay import names
from jump_width_holes_replay import components, neighbourhood
from jump_width_profiles_replay import bits


def induced(vertices, edges):
    return frozenset(e for e in edges if not e & ~vertices)


def graph(vertices, edges):
    return {x: sum(e ^ x for e in edges if e & x) for x in bits(vertices)}


@cache
def local(vertices, edges, incoming, cap):
    # A clique can be the exact root by adding a new bag above its host.
    _, query, build = directory(graph(vertices, edges), cap)
    if not query(incoming, vertices):
        return None
    tree, _ = build(incoming, vertices)
    assert tree[0] == incoming
    check(tree, vertices, edges, cap)
    return tree


def splice(tree, adhesion, child):
    """Duplicate the first host found in preorder, leaving the root fixed."""
    if not adhesion & ~tree[0]:
        return tree[0], tree, child
    for i in range(1, len(tree)):
        sub = splice(tree[i], adhesion, child)
        if sub is not None:
            return tree[:i] + (sub,) + tree[i+1:]
    return None


def glue(guide, completed, cap, parent=0):
    bag = guide[0]
    tree = local(bag, induced(bag, completed), parent & bag, cap)
    if tree is None:
        return None
    for branch in guide[1:]:
        child = glue(branch, completed, cap, bag)
        if child is None:
            return None
        adhesion = bag & branch[0]
        assert names(tree) & names(child) == adhesion == child[0]
        tree = splice(tree, adhesion, child)
        assert tree is not None and tree[0] == parent & bag
    return tree


def ports(guide, outside=0):
    """For each node give the names strictly across each incident edge."""
    bag = guide[0]
    sides = [outside] + [names(t) for t in guide[1:]]
    cuts = [(bag & side, side & ~bag) for side in sides]
    assert all(not a & b for (_, a), (_, b) in combinations(cuts, 2))
    yield bag, cuts
    if len(guide) == 3:
        left, right = guide[1:]
        yield from ports(left, outside | bag | names(right))
        yield from ports(right, outside | bag | names(left))


def cover(adhesion, missing):
    for size in range(adhesion.bit_count()+1):
        for anchors in combinations(bits(adhesion), size):
            if all(e & sum(anchors) for e in missing):
                return anchors
    raise AssertionError('no cover')


def certify(adj, nodes, added, completed, stats):
    """Check a minor model separately at each bag. Models may reuse names."""
    for bag, cuts in nodes:
        blocks = {x: x for x in bits(bag)}
        for adhesion, side in cuts:
            missing = induced(adhesion, added)
            if not missing:
                continue
            anchors = cover(adhesion, missing)
            full = [c for c in components(adj, side) if neighbourhood(adj, c) == adhesion]
            if len(full) < len(anchors):
                return False
            for x, c in zip(anchors, full):
                blocks[x] |= c

        used = 0
        for x, block in blocks.items():
            assert block & bag == x and not used & block
            assert list(components(adj, block)) == [block]
            used |= block
        for e in induced(bag, completed):
            x, y = bits(e)
            assert neighbourhood(adj, blocks[x]) & blocks[y]
        stats['checked local models'] += 1
        stats['nontrivial models'] += int(used != bag)
    return True


def trials(n, guide, edges, fork_fill, nodes, fill, stats):
    vertices = (1 << n)-1
    completed = edges | fill
    original, adhesion, fixed = (width(n, e) for e in (edges, completed, edges | fork_fill))
    assert original <= adhesion <= fixed
    stats['guide and graph pairs'] += 1
    if edges != completed:
        certified = certify(graph(vertices, edges), nodes, fill - edges, completed, stats)
        if certified:
            assert original == adhesion
            stats['certified with missing edges'] += 1
        elif original == adhesion:
            stats['equal without certificate'] += 1
    else:
        stats['clique adhesions'] += 1

    for cap in range(1, max(n, 1)+1):
        tree = glue(guide, completed, cap)
        assert (tree is not None) == (adhesion < cap), (guide, edges, cap)
        stats['capacity trials'] += 1
        if tree is None:
            stats['lost by completing adhesions'] += int(original < cap)
        else:
            check(tree, vertices, completed, cap)
            stats['checked trees'] += 1
            stats['gained over fixing forks'] += int(cap <= fixed)
    return original, adhesion, fixed


def setup(guide):
    nodes = list(ports(guide))
    # The parent-side description above must give precisely the same
    # intersections as reading the two original endpoint bags.
    fill = frozenset().union(*(pairs(a) for _, cuts in nodes for a, _ in cuts))

    def intersections(t):
        for child in t[1:]:
            yield t[0] & child[0]
            yield from intersections(child)

    assert fill == frozenset().union(*(pairs(s) for s in intersections(guide)))
    return nodes, fill


def sweep(parents, limit, stats):
    for n in range(limit+1):
        for guide, possible, fork_fill in guides(n, parents):
            check(guide, (1 << n)-1, possible, n)
            stats['guides'] += 1
            nodes, fill = setup(guide)
            for size in range(len(possible)+1):
                for choice in combinations(sorted(possible), size):
                    trials(n, guide, frozenset(choice), fork_fill, nodes, fill, stats)


def controls():
    stats = Counter()

    def test(n, guide, edges, expected, certified):
        check(guide, (1 << n)-1, edges, n)
        nodes, fill = setup(guide)
        before = stats['certified with missing edges']
        assert trials(n, guide, edges, pairs(guide[0]), nodes, fill, stats) == expected
        assert stats['certified with missing edges'] - before == int(certified)

    # Completing the single nontrivial intersection creates a triangle.
    test(4, (15, (5,), (8,)), frozenset(3 << i for i in range(3)), (1, 2, 3), False)

    # K_{3,m}. Completing the independent triple needs two anchors.
    for left, right, expected in [(1, 1, (2, 3, 3)), (1, 2, (3, 3, 3)), (2, 2, (3, 3, 4))]:
        n = 3 + left + right
        edges = frozenset(x | (1 << y) for x in bits(7) for y in range(3, n))
        root = (1 << (3+left))-1
        tip = 7 | (((1 << n)-1) ^ root)
        test(n, (root, (tip,), (0,)), edges, expected, min(left, right) >= 2)

    # The same anchor at the root can absorb separate components from
    # the two child sides. All three models can use different contractions.
    edges = frozenset(x | y for x in bits(3) for y in bits(28))
    test(5, (7, (11,), (19,)), edges, (2, 2, 2), True)
    print('path and complete bipartite controls', dict(sorted(stats.items())))


def main():
    stats = Counter()
    sweep((-1,), 4, stats)
    sweep((-1, 0, 0), 4, stats)
    sweep((-1, 0, 0, 1, 1), 3, stats)
    sweep((-1, 0, 0, 2, 2), 3, stats)
    assert all(stats[k] for k in ('lost by completing adhesions', 'gained over fixing forks',
                                  'certified with missing edges', 'equal without certificate'))
    print('single bag and fork through four, nested forks through three', dict(sorted(stats.items())))
    controls()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
