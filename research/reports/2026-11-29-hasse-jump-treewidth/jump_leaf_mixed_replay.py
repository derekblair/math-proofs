"""Check the improved graph argument independently of the profile sweep.

Split at arbitrary clique separators, without reading the promised guide.
Only then use that guide to locate and lay out the resulting atoms.
The reference width calculation uses elimination.
"""

from collections import Counter
from functools import cache
from itertools import combinations

from jump_leaf_adaptive_replay import improved
from jump_leaf_adhesion_replay import graph, induced
from jump_leaf_guide_replay import check, guides, pairs, width
from jump_width_holes_replay import components
from jump_width_profiles_replay import bits, subsets


@cache
def atoms(vertices, edges):
    adj = graph(vertices, edges)
    for cut in subsets(vertices, 0):
        if pairs(cut) <= edges:
            parts = list(components(adj, vertices ^ cut))
            if len(parts) > 1:
                return tuple(atom for c in parts
                             for atom in atoms(c | cut, induced(c | cut, edges)))
    return (vertices,)


@cache
def solve(n, edges):
    # A guess need not be right. If it returns anything it must return
    # the optimum. The first successful guess must equal the optimum.
    v = (1 << n)-1
    w = width(n, edges)
    for d in range(n+1):
        h = improved(n, edges, d)
        pieces = atoms(v, h)
        # Extra isolated vertices do not change the width.
        value = max(width(n, induced(c, h)) for c in pieces)
        assert value == width(n, h)
        for k in range(d+1):
            assert (value <= k) == (w <= k)
        if d == w:
            result = w, h, pieces
    return result


def edges_of(tree):
    for child in tree[1:]:
        yield tree[0] & child[0]
        yield from edges_of(child)


def parts(tree, a, roots):
    """Leave a zero tip in place of every detached subtree."""
    b = tree[0]
    out = [b]
    for child in tree[1:]:
        sub = parts(child, a, roots)
        if (b & child[0]).bit_count() > a:
            roots.append(sub)
            sub = (0,)
        out.append(sub)
    return tuple(out)


def names(tree):
    u = tree[0]
    for child in tree[1:]:
        u |= names(child)
    return u


def restrict(tree, v):
    return (tree[0] & v,) + tuple(restrict(t, v) for t in tree[1:])


def verify_layout(tree, piece, edges, a, m, stats):
    def visit(t, parent):
        bag = t[0]
        cover = bag & parent
        for child in t[1:]:
            cover |= bag & child[0]
        assert cover.bit_count() <= 3*a
        block = bag & ~parent
        assert block.bit_count() <= m
        for index, part in enumerate([block] + [visit(c, bag) for c in t[1:]]):
            if part:
                assert all(e & cover for e in edges if e & part and e & ~part)
                stats['cuts'] += 1
            if index:
                assert not block & part
                block |= part
        # Also check all intermediate unions for the binary layout.
        region = bag & ~parent
        for child in t[1:]:
            side = names(child) & ~bag
            assert not region & side
            region |= side
            assert all(e & cover for e in edges if e & region and e & ~region)
        assert block == region
        return block
    assert visit(tree, 0) == piece


def verify(n, tree, edges, stats):
    w, h, pieces = solve(n, edges)
    v = (1 << n)-1
    m = max(b.bit_count() for b in bag_list(tree))
    check(tree, v, edges, m)
    sizes = list(edges_of(tree))
    a = max((s.bit_count() for s in sizes if not pairs(s) <= h), default=0)
    stats['pairs'] += 1
    if a > w:
        stats['outside small-adhesion case'] += 1
        return
    check(tree, v, h, m)
    stats['promises'] += 1
    stats['adhesions of size w+1'] += sum(s.bit_count() == w+1 for s in sizes)
    stats['newly forced large adhesions'] += sum(
        s.bit_count() > a and not pairs(s) <= edges for s in sizes)
    roots = []
    roots.append(parts(tree, a, roots))
    for piece in pieces:
        local = induced(piece, h)
        witness = next(r for r in roots if not piece & ~names(r))
        sub = restrict(witness, piece)
        check(sub, piece, local, m)
        assert all(s.bit_count() <= a for s in edges_of(sub))
        verify_layout(sub, piece, local, a, m, stats)
        stats['atoms'] += 1


def bag_list(tree):
    yield tree[0]
    for c in tree[1:]:
        yield from bag_list(c)


def main():
    stats = Counter()
    for n in range(6):
        possible = sorted(pairs((1 << n)-1))
        for r in range(len(possible)+1):
            for es in combinations(possible, r):
                solve(n, frozenset(es))
                stats['all guesses'] += n+1
    for parents, limit in [((-1, 0, 0), 4), ((-1, 0, 0, 1, 1), 3)]:
        for n in range(limit+1):
            for t, possible, _ in guides(n, parents):
                for r in range(len(possible)+1):
                    for es in combinations(sorted(possible), r):
                        verify(n, t, frozenset(es), stats)
    print('all graphs through five, single forks through four, nested through three',
          dict(sorted(stats.items())))
    # Take w=3, N=4. The three-name large adhesion becomes a clique,
    # but completing the pair x,y in the final four-name bag is wrong.
    stats = Counter()
    t = (15, (23, (103, (480,), (0,)), (0,)), (0,))
    edges = frozenset({x | y for x in bits(7) for y in bits(120)} | {160, 320})
    verify(9, t, edges, stats)
    assert stats['newly forced large adhesions'] == 2
    assert width(9, edges) == 3 and width(9, edges | pairs(7) | pairs(96)) == 4
    print('mixed bipartite example', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
