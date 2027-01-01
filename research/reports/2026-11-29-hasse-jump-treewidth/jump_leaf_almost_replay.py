"""Split improved graphs at minimal almost-clique separators.

Choose splits without consulting the promised guide. Transport the guide
by the two minor maps, then check a small-adhesion layout at every atom.
The independent width oracle minimizes over elimination orders.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product

from jump_leaf_adaptive_replay import improved
from jump_leaf_adhesion_replay import graph, induced
from jump_leaf_guide_replay import check, guides, pairs, width
from jump_leaf_mixed_replay import (bag_list, edges_of, names, parts, restrict,
                                    verify_layout)
from jump_pair_projection_replay import treewidth
from jump_width_holes_replay import components, neighbourhood
from jump_width_profiles_replay import bits, subsets


def apices(cut, edges):
    """For a clique use deletion alone. For other cuts try every apex."""
    missing = pairs(cut) - edges
    if not missing:
        return (0,)
    return tuple(x for x in bits(cut) if all(e & x for e in missing))


def image(mask, keep, fibre, apex):
    return (mask & keep) | (apex if mask & fibre else 0)


def child(edges, cut, side, opposite, apex):
    keep = side | cut
    fibre = opposite if apex else 0
    target = induced(keep, edges) | pairs(cut)
    mapped = {image(e, keep, fibre, apex) for e in edges}
    assert {e for e in mapped if e.bit_count() == 2} == target
    return keep, target, fibre, apex


def splits(vertices, edges):
    """All binary splits, each side retaining at least one full component."""
    adj = graph(vertices, edges)
    for cut in subsets(vertices, 0):
        choices = apices(cut, edges)
        if not choices:
            continue
        pieces = list(components(adj, vertices ^ cut))
        full = [p for p in pieces if neighbourhood(adj, p) == cut]
        if len(full) < 2:
            continue
        for select in range(1, 1 << len(pieces), 2):
            left = sum(p for i, p in enumerate(pieces) if select >> i & 1)
            right = vertices ^ cut ^ left
            for l, r in product((p for p in full if p & left), (p for p in full if p & right)):
                for x in choices:
                    u = child(edges, cut, left, r, x)
                    v = child(edges, cut, right, l, x)
                    assert len(pairs(u[0]) - u[1]) + len(pairs(v[0]) - v[1]) < len(
                        pairs(vertices) - edges)
                    yield u, v


@cache
def first(vertices, edges):
    return next(splits(vertices, edges), ())


@cache
def exact(n, edges):
    # Names absent from the subproblem stay isolated.
    if n <= 5:
        return width(n, edges)
    return treewidth(n, [tuple(x.bit_length()-1 for x in bits(e)) for e in edges])


@cache
def solve(n, vertices, edges):
    step = first(vertices, edges)
    value = exact(n, edges)
    if step:
        assert value == max(solve(n, v, h) for v, h, _, _ in step)
    return value


def guesses(stats):
    for n in range(6):
        v = (1 << n)-1
        possible = sorted(pairs(v))
        for r in range(len(possible)+1):
            for es in combinations(possible, r):
                edges = frozenset(es)
                w = exact(n, edges)
                stats['graphs'] += 1
                for branch in splits(v, edges):
                    assert w == max(solve(n, u, h) for u, h, _, _ in branch)
                    stats['first splits'] += 1
                    stats['using contraction'] += int(bool(branch[0][2]))
                for d in range(n+1):
                    value = solve(n, v, improved(n, edges, d))
                    stats['guesses'] += 1
                    for k in range(d+1):
                        assert (value <= k) == (w <= k)
                        stats['decisions'] += 1

                # Even cuts larger than the width can preserve separation.
                h = improved(n, edges, w)
                old, new = graph(v, edges), graph(v, h)
                for s in subsets(v, 0):
                    if s.bit_count() <= w or not apices(s, h):
                        continue
                    before = set(components(old, v ^ s))
                    assert before == set(components(new, v ^ s))
                    if len(before) >= 2:
                        stats['large separating cuts'] += 1
                        stats['width plus two'] += int(s.bit_count() == w+2)


def transport(tree, keep, fibre, apex):
    return (image(tree[0], keep, fibre, apex),) + tuple(
        transport(c, keep, fibre, apex) for c in tree[1:])


def descend(tree, vertices, edges, a, m, stats):
    check(tree, vertices, edges, m)
    assert all(s.bit_count() <= a or apices(s, edges) for s in edges_of(tree))
    step = first(vertices, edges)
    if step:
        for keep, target, fibre, apex in step:
            mapped = transport(tree, keep, fibre, apex)
            for s, t in zip(edges_of(tree), edges_of(mapped), strict=True):
                assert t == image(s, keep, fibre, apex)
                assert t.bit_count() <= s.bit_count()
                stats['moved apex onto adhesion'] += int(bool(apex & t & ~s))
            stats['minor maps'] += 1
            stats['contractions'] += int(bool(fibre))
            descend(mapped, keep, target, a, m, stats)
        return

    roots = []
    roots.append(parts(tree, a, roots))
    root = next(r for r in roots if names(r) == vertices)
    sub = restrict(root, vertices)
    check(sub, vertices, edges, m)
    assert all(s.bit_count() <= a for s in edges_of(sub))
    verify_layout(sub, vertices, edges, a, m, stats)
    stats['atoms'] += 1


def verify(n, tree, edges, stats):
    v = (1 << n)-1
    m = max(b.bit_count() for b in bag_list(tree))
    check(tree, v, edges, m)
    w = exact(n, edges)
    h = improved(n, edges, w)
    a = max((s.bit_count() for s in edges_of(tree) if not apices(s, h)), default=0)
    stats['pairs'] += 1
    if a <= w:
        stats['promises'] += 1
        stats['large nonclique in guide'] += int(any(
            s.bit_count() > a and not pairs(s) <= h for s in edges_of(tree)))
        descend(tree, v, h, a, m, stats)
    return w, h, a


def ring():
    # Five independent pairs on a path, closed into a cycle by z.
    # The three internal pairs each have their own extra common neighbour.
    layers = [3 << (2*i) for i in range(5)]
    z = 1 << 10
    ring_names = (1 << 11)-1
    tips = [1 << j for j in range(11, 14)]
    joins = list(zip(layers, layers[1:])) + [(z, layers[0] | layers[-1])]
    joins += list(zip(layers[1:-1], tips))
    edges = frozenset(x | y for u, v in joins for x in bits(u) for y in bits(v))
    tree = (layers[3] | layers[4] | z,)
    for i in reversed(range(3)):
        tree = (layers[i] | layers[i+1] | z, tree, (layers[i+1] | tips[i],))
    stats = Counter()
    w, h, a = verify(14, tree, edges, stats)
    assert (w, a) == (4, 0) and solve(14, (1 << 14)-1, h) == w
    assert h - edges == set(layers[1:-1])
    core = graph(ring_names, induced(ring_names, h))
    for cut in subsets(ring_names, 0):
        if cut.bit_count() <= 2 or pairs(cut) <= h:
            assert len(list(components(core, ring_names ^ cut))) == 1
            stats['core cuts'] += 1
    print('fourteen-name ring', dict(sorted(stats.items())))


def main():
    stats = Counter()
    guesses(stats)
    print('all graphs through five', dict(sorted(stats.items())))
    stats = Counter()
    for parents, limit in [((-1, 0, 0), 4), ((-1, 0, 0, 1, 1), 3)]:
        for n in range(limit+1):
            for tree, possible, _ in guides(n, parents):
                for size in range(len(possible)+1):
                    for es in combinations(sorted(possible), size):
                        verify(n, tree, frozenset(es), stats)
    assert stats['moved apex onto adhesion']
    print('forks through four, nested through three', dict(sorted(stats.items())))
    ring()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
