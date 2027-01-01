"""Certify just one maximum-width local graph at the previous budget.

Find the completed width before choosing the threshold. The construction
only uses components strictly on the other side of a guide edge. Extra
contacts after improvement are allowed. A failed test is inconclusive.
"""

from collections import Counter
from itertools import combinations

from jump_leaf_adaptive_replay import improved, valid
from jump_leaf_adhesion_replay import cover, glue, graph, induced, local, setup
from jump_leaf_guide_replay import check, guides, pairs, width
from jump_width_holes_replay import components, neighbourhood
from jump_width_profiles_replay import bits


def certify(adj, current, completed, bag, cuts, W):
    assignment = {x: x for x in adj}
    used = 0
    for s, outside in cuts:
        assert s.bit_count() <= W+1
        anchors = cover(s, pairs(s) - current)
        if not anchors:
            continue
        full = [c for c in components(adj, outside)
                if not s & ~neighbourhood(adj, c)]
        if len(full) < len(anchors):
            return False
        for x, c in zip(anchors, full):
            assert not c & (bag | used)
            used |= c
            for v in bits(c):
                assignment[v] = x
    assert valid(adj, current, induced(bag, completed), assignment)
    return True


def solve(n, guide, edges, stats):
    vertices = (1 << n)-1
    nodes, fill = setup(guide)
    completed = edges | fill
    for W in range(n+1):
        tree = glue(guide, completed, W+1)
        if tree is not None:
            break
    else:
        raise AssertionError('no local solution')
    check(tree, vertices, completed, W+1)
    if W == 0:
        stats['zero'] += 1
        return 0, W
    current = improved(n, edges, W-1)
    adj = graph(vertices, current)
    results = []
    for bag, cuts in nodes:
        fails = local(bag, induced(bag, completed), 0, W) is None
        passes = certify(adj, current, completed, bag, cuts, W)
        results.append((fails, passes))
    assert any(fails for fails, _ in results)
    if (True, True) in results:
        stats['certified positive width'] += 1
        stats['some bags fail certificate'] += not all(passes for _, passes in results)
        stats['some critical bags fail certificate'] += (True, False) in results
        return W, W
    # Find the true width using the original small-bag directory.
    for w in range(W):
        alt = local(vertices, edges, 0, w+1)
        if alt is not None:
            check(alt, vertices, edges, w+1)
            stats['strict excess'] += 1
            return w, W
    stats['equal without certificate'] += 1
    return W, W


def main():
    stats = Counter()
    for parents, limit in [((-1,), 4), ((-1, 0, 0), 4),
                           ((-1, 0, 0, 1, 1), 3), ((-1, 0, 0, 2, 2), 3)]:
        for n in range(limit+1):
            for guide, possible, _ in guides(n, parents):
                _, fill = setup(guide)
                for size in range(len(possible)+1):
                    for chosen in combinations(sorted(possible), size):
                        edges = frozenset(chosen)
                        w, W = solve(n, guide, edges, stats)
                        assert (w, W) == (width(n, edges), width(n, edges | fill))
                        stats['pairs'] += 1
    print('completed optimum then one lower trial', dict(sorted(stats.items())))
    assert stats['equal without certificate'] and stats['strict excess']

    # One four-cycle and two disjoint three-vertex paths. The path bag
    # would require two disjoint triangles, but only the cycle matters.
    edges = frozenset((5, 6, 9, 10, 48, 96, 384, 768))
    guide = (15, (1008, (80,), (640,)), (0,))
    check(guide, 1023, edges, 10)
    sample = Counter()
    assert solve(10, guide, edges, sample) == (2, 2)
    assert sample['some critical bags fail certificate'] == 1
    assert improved(10, edges, 2) == edges
    print('a four-cycle and two paths', dict(sorted(sample.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
