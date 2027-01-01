"""Section 16.1. Global descent from arbitrary offending bags.

For each labelled graph through five vertices compare elimination orders with
an independent oracle enumerating chordal supergraphs. Reroot an optimum at
each of its nodes. From both that optimum (before rerooting) and the one-bag
decomposition, split repeatedly until every occurrence passes the open-side
test. The latter run need not end at optimum width. Check the profile against
the tree *before* any duplication for rerooting. No equal bags are coalesced.
"""

from collections import Counter
from itertools import combinations, permutations

from jump_guide_recover_replay import bag, node_at, positions
from jump_guide_search_replay import all_subsets, guards
from jump_width_holes_replay import adjacency
from jump_width_profiles_replay import bits


def chordal_widths(graphs):
    """Minimize largest clique size over chordal supergraphs, by edge mask."""
    widths = []
    for adj in graphs:
        largest = 0
        for mask in range(1, sum(adj) + 1):
            degrees = {(adj[v] & mask).bit_count() for v in bits(mask)}
            size = mask.bit_count()
            # In at most five vertices a 2-regular induced subgraph
            # with at least four vertices can only be a chordless cycle.
            if size >= 4 and degrees == {2}:
                largest = len(adj) + 1
                break
            if degrees == {size - 1}:
                largest = max(largest, size)
        widths.append(largest)
    for code in reversed(range(len(graphs))):
        for edge in bits((len(graphs) - 1) ^ code):
            widths[code] = min(widths[code], widths[code | edge])
    return widths


def elimination(adj, order):
    graph = adj.copy()
    bags = []
    for v in order:
        later = graph[v]
        for w in bits(later):
            graph[w] = (graph[w] | later) & ~(v | w)
        bags.append(v | later)
    return bags


def optimum_tree(adj):
    """Use an optimum order with as much total bag mass as possible."""
    def score(order):
        bags = elimination(adj, order)
        sizes = [b.bit_count() for b in bags]
        return max(sizes, default=0), -sum(sizes), order, bags

    largest, _, order, bags = min(map(score, permutations(adj)))
    # Join each eliminated vertex below its first later neighbour,
    # or below the empty root when it has none.
    children = {v: [] for v in (*order, 0)}
    for i, v in enumerate(order):
        w = next((u for u in order[i+1:] if u & bags[i]), 0)
        children[w].append(v)

    def build(v):
        z = bags[order.index(v)] if v else 0
        tree = ('tip', z)
        for w in children[v]:
            tree = ('fork', z, build(w), tree)
        return tree

    return largest, build(0)


def validate(adj, tree):
    """Every vertex has exactly one introduction and each edge is covered."""
    seen = 0
    together = {v: 0 for v in adj}
    occurrences = Counter()
    for path, sub in positions(tree):
        z = bag(sub)
        above = bag(node_at(tree, path[:-1])) if path else 0
        assert not (seen & z & ~above)
        seen |= z
        for v in bits(z):
            together[v] |= z
        occurrences[z] += 1
    assert seen == sum(adj)
    assert all(not adj[v] & ~together[v] for v in adj)
    return occurrences


def reroot(tree, path):
    outside = ('tip', 0)
    for turn in path:
        _, z, left, right = tree
        tree, other = (right, left) if turn else (left, right)
        outside = ('fork', z, outside, other)
    return ('fork', bag(tree), tree, outside)


def check_reroot(adj, tree, path, old):
    w = bag(node_at(tree, path))
    rooted = reroot(tree, path)
    assert bag(rooted) == w
    assert validate(adj, rooted) == old + Counter([w, 0])
    return rooted


def separations(adj):
    """Enumerate ternary partitions, ignoring assignments inside the cut."""
    full = sum(adj)
    for x in range(full + 1):
        for left in all_subsets(full ^ x):
            right = full ^ (left | x)
            if not any(adj[v] & right for v in bits(left)):
                yield left, x, right


def defect(parts, w):
    bad = [(w & left, w & x, w & right) for left, x, right in parts
           if min((w & left).bit_count(), (w & right).bit_count()) > (x & ~w).bit_count()]
    if not bad:
        return None
    # Prefer witnesses with both terminal classes large. Then minimize
    # the cut with common names forced, allowing terminal deletion.
    a, c, b = max(bad, key=lambda t: min(t[0].bit_count(), t[2].bit_count()))
    return min(((left, x, right) for left, x, right in parts
                if not (a & right or b & left or c & ~x)),
               key=lambda s: (s[1].bit_count(), (s[1] & w).bit_count()))


def split(tree, cut, stats):
    left, x, right = cut
    width = bag(tree).bit_count()

    def copies(node):
        z = bag(node)
        children = [copies(child) for child in node[2:]]
        names = z
        for subnames, _, _ in children:
            names |= subnames
        a, b = (z & left) | (names & x), (z & right) | (names & x)
        small, big = sorted((a.bit_count(), b.bit_count()))
        assert big <= z.bit_count()
        if big == z.bit_count():
            assert small < width
        if z == bag(tree):
            assert big < width
        stats['positions compared'] += 1
        stats['positions extended'] += bool(names & x & ~z)
        return (names, (node[0], a, *(u for _, u, _ in children)),
                (node[0], b, *(v for _, _, v in children)))

    _, u, v = copies(tree)
    assert x.bit_count() < width
    return ('fork', x, u, v)


def profile(occurrences, n):
    sizes = Counter()
    for w, count in occurrences.items():
        sizes[w.bit_count()] += count
    return tuple(sizes[j] for j in range(n, -1, -1))


def descend(adj, tree, best, optimal, stats):
    parts = list(separations(adj))
    cuts = {}
    steps = 0
    old = validate(adj, tree)
    while True:
        for w in old:
            if w not in cuts:
                cuts[w] = defect(parts, w)
        targets = [(bag(sub).bit_count(), len(path), path, bag(sub))
                   for path, sub in positions(tree) if cuts[bag(sub)] is not None]
        if not targets:
            break
        size, depth, path, w = max(targets)
        rooted = check_reroot(adj, tree, path, old)
        tree = split(rooted, cuts[w], stats)
        new = validate(adj, tree)
        before, after = profile(old, len(adj)), profile(new, len(adj))
        assert after < before
        first = next(i for i, (a, b) in enumerate(zip(after, before)) if a != b)
        assert len(adj) - first >= size
        stats['splits'] += 1
        stats['non-root splits'] += bool(depth)
        stats['splits at repeated bags'] += old[w] > 1
        stats['largest depth'] = max(stats['largest depth'], depth)
        steps += 1
        old = new

    # Recheck the final tree against every guarded cut, even with
    # separator names on either side.
    for d in range(sum(adj) + 1):
        for x in range(sum(adj) + 1):
            if guards(adj, d, x):
                for w in old:
                    assert min((w & d & ~x).bit_count(),
                               (w & ~d & ~x).bit_count()) <= (x & ~w).bit_count()
    largest = max(map(int.bit_count, old))
    assert largest >= best and (not optimal or largest == best)
    stats['starts'] += 1
    stats['multiple steps'] += steps > 1
    stats['most steps'] = max(stats['most steps'], steps)
    stats['ends above optimum'] += largest > best


def main():
    optimum, single = Counter(), Counter()
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        graphs = [adjacency(n, [e for i, e in enumerate(pairs) if code >> i & 1])
                  for code in range(1 << len(pairs))]
        for adj, best in zip(graphs, chordal_widths(graphs)):
            width, tree = optimum_tree(adj)
            assert width == best
            old = validate(adj, tree)
            for path, _ in positions(tree):
                check_reroot(adj, tree, path, old)
                optimum['positions rerooted'] += 1
            descend(adj, tree, best, True, optimum)
            descend(adj, ('tip', sum(adj)), best, False, single)
    print('optimum starts', dict(sorted(optimum.items())))
    print('one-bag starts', dict(sorted(single.items())))
    assert optimum['non-root splits'] and optimum['splits at repeated bags']
    assert optimum['multiple steps'] and single['multiple steps']
    assert single['ends above optimum']

    # A path 0-1-2-3-4 with a four-clique at 0 certifying optimality.
    # Reroot at {0,1,3,4}. The minimum guard {2} between {0,1} and
    # {3,4} must be extended past {1,3} on the way up from {1,2,3}.
    edges = [(i, i+1) for i in range(4)] + list(combinations([0, 5, 6, 7], 2))
    adj = adjacency(8, edges)
    tree = ('fork', 1, ('tip', 0b11100001),
            ('fork', 0b11011, ('tip', 0),
             ('fork', 0b01010, ('tip', 0b01110), ('tip', 0))))
    assert defect(list(separations(adj)), 0b11011)[1] == 1 << 2
    control = Counter()
    descend(adj, tree, 4, True, control)
    assert control['positions extended'] and control['multiple steps']
    print('path and four-clique', dict(sorted(control.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
