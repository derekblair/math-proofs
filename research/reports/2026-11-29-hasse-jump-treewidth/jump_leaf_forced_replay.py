"""Test simultaneous k-improvement and exact adhesion decisions.

Each affordable deletion preserves its component partition under a
round of improvement. Indeed any new edge joining distinct surviving
components would have this same deletion as an affordable separator.
Thus a second round can never add a pair. The replay checks this
invariant as well as running the second round on the changed graph.
"""

from collections import Counter
from itertools import combinations

from jump_guide_first_replay import cuts, flow_cut
from jump_leaf_adhesion_replay import certify, glue, graph, setup
from jump_leaf_guide_replay import check, guides, pairs, width
from jump_width_holes_replay import components
from jump_width_profiles_replay import bits


def improve(n, edges, k, stats):
    """Use the current graph throughout the round, accumulating new pairs."""
    vertices = (1 << n)-1
    adj = graph(vertices, edges)
    added = set()
    for pair in pairs(vertices) - edges:
        x, y = bits(pair)
        cut = flow_cut(adj, vertices, x, y, k, k, stats)
        stats['flows'] += 1
        # Compare the protected split-network answer with literal deletion.
        separating = []
        for deleted in cuts(vertices ^ pair, k):
            stats['deletions'] += 1
            if not any(c & pair == pair for c in components(adj, vertices ^ deleted)):
                separating.append(deleted)
        if cut is None:
            assert not separating
            added.add(pair)
        else:
            assert cut in separating and cut.bit_count() == min(d.bit_count() for d in separating)
            stats['cuts at budget'] += int(cut.bit_count() == k)
    return edges | added


def saturate(n, edges, k, stats):
    vertices = (1 << n)-1
    initial = graph(vertices, edges)
    before = width(n, edges)
    current = edges
    for j in range(n*n+1):
        nxt = improve(n, current, k, stats)
        stats['rounds'] += 1
        if nxt == current:
            assert j <= 1
            stats['thresholds'] += 1
            return current
        assert current < nxt
        stats['strict rounds'] += 1
        stats['added pairs'] += len(nxt - current)
        after = width(n, nxt)
        assert (before <= k) == (after <= k)
        stats['strict on feasible'] += int(before <= k)
        stats['width increased above budget'] += int(after > before)
        adj = graph(vertices, nxt)
        for deleted in cuts(vertices, k):
            remaining = vertices ^ deleted
            assert set(components(initial, remaining)) == set(components(adj, remaining))
            stats['preserved partitions'] += 1
        current = nxt
    raise AssertionError('round bound exceeded')


def sweep():
    stats = Counter()
    saturated = {}
    for n in range(6):
        possible = sorted(pairs((1 << n)-1))
        for size in range(len(possible)+1):
            for chosen in combinations(possible, size):
                edges = frozenset(chosen)
                stats['graphs'] += 1
                previous = frozenset(possible)
                for k in range(n+1):
                    result = saturate(n, edges, k, stats)
                    assert edges <= result <= previous
                    saturated[n, edges, k] = previous = result
    assert stats['strict on feasible'] and stats['width increased above budget']
    print('all graphs through five names, thresholds zero through n', dict(sorted(stats.items())))
    return saturated


def test(n, guide, edges, fill, k, saturated, stats):
    stats['guide trials'] += 1
    if not fill <= saturated:
        return
    # Use only the original graph and its original adhesion completion.
    # Extra edges of the saturation may lie outside the given guide.
    completed = edges | fill
    tree = glue(guide, completed, k+1)
    assert (tree is not None) == (width(n, edges) <= k)
    if tree is not None:
        check(tree, (1 << n)-1, completed, k+1)
        stats['trees'] += 1
    stats['certified'] += 1
    if not fill <= edges:
        stats['new yes' if tree is not None else 'new no'] += 1


def guide_sweep(saturated):
    stats = Counter()
    for parents, limit in [((-1,), 4), ((-1, 0, 0), 4),
                           ((-1, 0, 0, 1, 1), 3), ((-1, 0, 0, 2, 2), 3)]:
        for n in range(limit+1):
            for guide, possible, _ in guides(n, parents):
                _, fill = setup(guide)
                for size in range(len(possible)+1):
                    for chosen in combinations(sorted(possible), size):
                        edges = frozenset(chosen)
                        for k in range(max(1, n)):
                            test(n, guide, edges, fill, k, saturated[n, edges, k], stats)
    assert stats['new no']
    print('single bag and fork through four, nested forks through three', dict(sorted(stats.items())))

    # Feasible graphs with nontrivial improvement first appear at five
    # names. Take every labelling and every covering single-fork guide.
    stats = Counter()
    graphs = [frozenset(x | y for x in bits(a) for y in bits(31 ^ a)) for a in pairs(31)]
    for guide, possible, _ in guides(5, (-1, 0, 0)):
        nodes, fill = setup(guide)
        for edges in graphs:
            if not edges <= possible:
                continue
            result = saturated[5, edges, 2]
            test(5, guide, edges, fill, 2, result, stats)
            if fill <= result and not fill <= edges:
                if not certify(graph(31, edges), nodes, fill - edges, edges | fill, Counter()):
                    stats['beyond original full components'] += 1
    assert stats['new yes'] and stats['beyond original full components']
    print('all labelled K(2,3) and covering forks at width two', dict(sorted(stats.items())))


def mixed_control():
    # The independent triple 0,1,2 has one full component on each side
    # (3 and 4). Vertices 5 and 6 attach to 0 and 1 only. Four disjoint
    # paths force 01 at width three. The remaining missing edges have
    # vertex cover {2}, so each local minor needs just one contraction.
    guide = (0b1101111, (0b0010111,), (0,))
    edges = frozenset(x | y for x in bits(7) for y in bits(24))
    edges |= frozenset(x | y for x in bits(3) for y in bits(96))
    check(guide, 127, edges, 7)
    nodes, fill = setup(guide)
    completed = edges | fill
    assert not certify(graph(127, edges), nodes, fill - edges, completed, Counter())
    stats = Counter()
    result = saturate(7, edges, 3, stats)
    assert result == edges | {3} and not fill <= result
    assert certify(graph(127, result), nodes, fill - result, completed, stats)
    assert stats['nontrivial models'] == 2
    assert width(7, edges) == width(7, completed) == 3
    check(glue(guide, completed, 4), 127, completed, 4)
    print('mixed forced edge and full-component contractions', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    guide_sweep(sweep())
    mixed_control()
