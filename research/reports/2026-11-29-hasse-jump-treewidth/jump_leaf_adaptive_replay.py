"""Check greedy contractions, single-bag rejection and the exact fallback.

The decision uses local and global directory queries. Independent elimination
evaluates the answer only after the search has chosen its branch.
"""

from collections import Counter
from functools import cache
from itertools import combinations

from jump_leaf_adhesion_replay import glue, graph, induced, local, setup
from jump_leaf_forced_replay import improve
from jump_leaf_guide_replay import check, guides, width
from jump_width_holes_replay import components, neighbourhood
from jump_width_profiles_replay import bits


def forks(tree):
    return 0 if len(tree) == 1 else 1 + sum(forks(t) for t in tree[1:])


@cache
def improved(n, edges, k):
    return improve(n, edges, k, Counter())


def propose(adj, current, bag, needed):
    """Assign each component to a contact maximizing newly witnessed pairs."""
    assignment = {x: x for x in adj}
    seen = set(current)
    for c in sorted(components(adj, sum(adj) ^ bag), key=lambda m: m & -m):
        near = neighbourhood(adj, c) & bag
        choices = {x: {x | y for y in bits(near ^ x) if x | y in needed - seen}
                   for x in bits(near)}
        if not choices:
            continue
        x = min(choices, key=lambda a: (-len(choices[a]), a))
        if choices[x]:
            seen.update(choices[x])
            for v in bits(c):
                assignment[v] = x
    return assignment


def valid(adj, current, need, assignment):
    for x in adj:
        preimage = sum(y for y in adj if assignment[y] == x)
        if preimage and len(list(components(adj, preimage))) != 1:
            return False
    lifted = {assignment[x] | assignment[y] for e in current for x, y in [tuple(bits(e))]}
    return need <= lifted


@cache
def model(n, current, bag, need):
    adj = graph((1 << n)-1, current)
    mapping = propose(adj, current, bag, need)
    return valid(adj, current, need, mapping)


def trial(n, guide, edges, nodes, fill, k, stats):
    full = (1 << n)-1
    completed = edges | fill
    tree = glue(guide, completed, k+1)
    if tree is not None:
        stats['local success'] += 1
    else:
        current = improved(n, edges, k)
        tests = set()
        for bag, _ in nodes:
            target = induced(bag, completed)
            cert = model(n, current, bag, target)
            blocked = local(bag, target, 0, k+1) is None
            tests.add((cert, blocked))
        if (True, True) in tests:
            stats['local rejection'] += 1
            stats['partial certificate'] += int(any(not c for c, _ in tests))
        else:
            assert (False, True) in tests
            tree = local(full, edges, 0, k+1)
            stats['fallback yes' if tree else 'fallback no'] += 1
    assert (tree is not None) == (width(n, edges) <= k)
    if tree is not None:
        check(tree, full, edges, k+1)
        assert forks(tree) <= n + 2*forks(guide)
    stats['trials'] += 1


def main():
    stats = Counter()
    for parents, limit in [((-1,), 4), ((-1, 0, 0), 4),
                           ((-1, 0, 0, 1, 1), 3), ((-1, 0, 0, 2, 2), 3)]:
        for n in range(limit+1):
            for guide, possible, _ in guides(n, parents):
                nodes, fill = setup(guide)
                for size in range(len(possible)+1):
                    for chosen in combinations(sorted(possible), size):
                        edges = frozenset(chosen)
                        for k in range(max(1, n)):
                            trial(n, guide, edges, nodes, fill, k, stats)
    assert all(stats[key] for key in ('local success', 'local rejection', 'fallback yes', 'fallback no'))
    print('guide decisions', dict(sorted(stats.items())))

    # A disconnected fibre and a missing edge each invalidate a map.
    path = frozenset((3, 6))
    adj = graph(7, path)
    assert not valid(adj, path, frozenset(), {1: 1, 2: 2, 4: 1})
    assert not valid(adj, path, {5}, {1: 1, 2: 2, 4: 4})
    assert valid(adj, path, {5}, {1: 1, 2: 1, 4: 4})

    # At the independent triple, the best remaining anchor changes
    # after improvement. Each local graph needs a different outside name.
    guide = (0b1101111, (0b0010111,), (0,))
    edges = frozenset(x | y for x in bits(7) for y in bits(24))
    edges |= frozenset(x | y for x in bits(3) for y in bits(96))
    nodes, fill = setup(guide)
    current = improved(7, edges, 3)
    assert current == edges | {3}
    assert any(not model(7, edges, u, induced(u, edges | fill)) for u, _ in nodes)
    assert all(model(7, current, u, induced(u, edges | fill)) for u, _ in nodes)
    print('rejected two invalid maps and checked the mixed seven-name certificate')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
