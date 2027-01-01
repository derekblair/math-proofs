"""Check hidden trees against component guesses and explicit elimination.

The target has a unary root above a fork with two tips. Both nonterminals
may repeat. Compare all top bags, before and after allowing repetitions.
The oracle starts with actual retained bags and adds one bag per remaining
vertex. It uses neither graph components nor the local edge separation rule.
"""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product

from jump_leaf_repeat_replay import merge
from jump_width_bulk_replay import attachments
from jump_width_holes_replay import adjacency, components, neighbourhood
from jump_width_profiles_replay import bits, subsets


def guessed(required, choices, repeat):
    """Run the ternary table on a previously guessed, completed graph."""
    def extend(options, left, right):
        rows = merge(required, options, left, right)
        if repeat:
            fresh = rows
            while fresh:
                fresh = merge(required, options, fresh, {(0, 0)}) - rows
                rows.update(fresh)
                assert len(rows) <= 3**len(required)
        return rows

    live = sum(required)
    top, fork, left, right = [[b for b in opts if not b & ~live] for opts in choices]
    below = extend(fork, {(a, a) for a in left}, {(b, b) for b in right})
    return {(seen, bag) for bag, seen in extend(top, below, {(0, 0)}) if seen == live}


def direct(adj, boundary, cap, stats):
    """Saturate hidden trees on all names, then attach or repeat locally."""
    vertices = sum(adj)
    small = [b for b in subsets(vertices, 0) if b.bit_count() <= cap]
    hidden = {(b, b) for b in small}
    while True:
        more = merge(adj, small, hidden, hidden) - hidden
        if not more:
            break
        hidden.update(more)
        assert len(hidden) <= 3**len(adj)
    stats['hidden rows'] += len(hidden)

    @cache
    def attach(bag, seen):
        eligible = [row for row in hidden if not row[1] & boundary & ~bag]
        return merge(adj, [bag], [(bag, seen)], eligible)

    @cache
    def position(options, left=None, right=None, repeat=False):
        if left is None:
            rows = {(b, b) for b in options}
        else:
            rows = merge(adj, options, left, right)
        fresh = rows
        while fresh:
            more = set().union(*(attach(*row) for row in fresh))
            if repeat:
                more.update(merge(adj, options, fresh, {(0, 0)}))
            fresh = more - rows
            rows.update(fresh)
            assert len(rows) <= 3**len(adj)
        return frozenset(rows)

    def solve(choices, repeat):
        top, fork, left, right = choices
        below = position(fork, position(left), position(right), repeat)
        rows = position(top, below, position((0,)), repeat)
        return {b for b, seen in rows if seen == vertices}
    return solve


def chains(choices, repeat):
    """Enumerate connected placements, retaining a witness for each signature."""
    top, fork, left, right = choices

    def grow(bags, seen, options):
        # Repeating an identical bag adds no coverage or attachment point.
        yield bags, seen
        if repeat:
            for b in options:
                if b != bags[0] and not b & seen & ~bags[0]:
                    yield from grow((b,) + bags, seen | b, options)

    # The set of bags suffices for the eventual hidden attachments. Only
    # the top bag and union affect possible further connected extensions.
    stems = {}
    for a, b, c in product(left, right, fork):
        if not a & b & ~c:
            for bags, seen in grow((c, a, b), a | b | c, fork):
                stems[bags[0], seen, frozenset(bags)] = bags
    result = {}
    for (c, seen, _), stem in stems.items():
        for b in top:
            if not b & seen & ~c:
                for bags, live in grow((b,) + stem, seen | b, top):
                    result[live, bags[0], frozenset(bags)] = bags
    return result


def reconstruct(vertices, edges, cap, live, bags):
    """Eliminate all hidden names first, then hang the bags in reverse order."""
    if any(not any(x & b and y & b for b in bags)
           for x, y in edges if x & live and y & live):
        return False
    for order in permutations(bits(vertices ^ live)):
        graph = {x: 0 for x in bits(vertices)}
        for x, y in edges:
            graph[x] |= y
            graph[y] |= x
        history = []
        for x in order:
            later = graph.pop(x)
            if later.bit_count() >= cap:
                break
            history.append((x, later))
            for y in bits(later):
                graph[y] = (graph[y] | later) & ~(x | y)
        else:
            whole = list(bags)
            fork = len(bags)-3
            parents = [None] + list(range(fork)) + [fork, fork]
            for x, later in reversed(history):
                parent = next((i for i, b in enumerate(whole) if not later & ~b), None)
                if parent is None:
                    break
                whole.append(x | later)
                parents.append(parent)
            else:
                # Validate the original graph on the resulting tree. Each
                # occurrence subtree must have exactly one highest node.
                assert all(b.bit_count() <= cap for b in whole)
                starts = [b if p is None else b & ~whole[p] for b, p in zip(whole, parents)]
                assert all(sum(bool(x & b) for b in starts) == 1 for x in bits(vertices))
                assert all(any(x & b and y & b for b in whole) for x, y in edges)
                return True
    return False


def replay(n, pairs, boundary, cap, targets, stats):
    vertices = (1 << n)-1
    edges = frozenset((1 << i, 1 << j) for i, j in pairs)
    adj = adjacency(n, pairs)
    tests = [(boundary | on, required)
             for on, required in attachments(boundary, vertices ^ boundary, edges, cap)]
    solve = direct(adj, boundary, cap, stats)

    @cache
    def possible(live, bags):
        return reconstruct(vertices, edges, cap, live, bags)

    answers = []
    for target in targets:
        choices = tuple(tuple(b for b in subsets(vertices, 0) if b & boundary == mask
                              and (b & ~boundary).bit_count() <= load and b.bit_count() <= cap)
                        for mask, load in target)
        stats['targets'] += 1
        fixed = set()
        for repeat in (False, True):
            expected = {(live, top) for (live, top, _), bags in chains(choices, repeat).items()
                        if possible(live, bags)}
            actual = set()
            for live, required in tests:
                rows = guessed(required, choices, repeat)
                assert all(z == live for z, _ in rows)
                actual.update(rows)
            assert actual == expected, (pairs, boundary, cap, target, repeat, actual, expected)
            roots = solve(choices, repeat)
            assert roots == {b for _, b in expected}, (pairs, cap, target, repeat, roots, expected)
            stats['top bags'] += len(roots)
            if not repeat:
                fixed = actual
        assert fixed <= actual
        stats['strict pair gains'] += int(fixed < actual)
        stats['strict decision gains'] += int(not fixed and bool(actual))
        stats['rejected'] += int(not actual)
        stats['expanded pairs'] += len(actual)
        for live, _ in actual:
            pieces = list(components(adj, vertices ^ live))
            stats['multiple pieces'] += int(len(pieces) > 1)
            stats['empty contact'] += int(any(not neighbourhood(adj, c) for c in pieces))
            stats['filled contact'] += int(any(
                y & ~adj[x] for c in pieces for x, y in combinations(bits(neighbourhood(adj, c)), 2)))
        answers.append((fixed, actual))
    return answers


def main():
    stats = Counter()
    for n in range(5):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if code >> i & 1]
            stats['graphs'] += 1
            for size in range(max(0, n-2), min(n, 3)+1):
                boundary = (1 << size)-1
                masks = (boundary & 1, 0, boundary & 2, boundary & 4)
                for cap in range(1, 4):
                    limits = [range(1+min(n-size, cap-mask.bit_count())) for mask in masks]
                    targets = [tuple(zip(masks, loads)) for loads in product(*limits)]
                    replay(n, edges, boundary, cap, targets, stats)
    assert stats['rejected'] and stats['multiple pieces'] and stats['empty contact']
    print('fork below a unary root', dict(sorted(stats.items())))

    stats = Counter()
    # The two nonadjacent contacts must meet on the retained tree, and
    # completing them in the hidden piece raises the width from one to two.
    split = ((1, 0), (0, 0), (2, 0), (0, 0))
    together = ((3, 0), (0, 0), (0, 0), (0, 0))
    for cap in (2, 3):
        apart, joined = replay(3, [(0, 2), (1, 2)], 3, cap, [split, together], stats)
        assert apart == (set(), set())
        assert joined == (({(3, 3)},)*2 if cap == 3 else (set(), set()))

    # At width one the middle edges of this path need distinct copies
    # between the two endpoint masks, even after taking all guesses.
    path = [(0, 2), (2, 3), (3, 4), (4, 1)]
    target = ((1, 1), (0, 2), (2, 1), (0, 0))
    [(fixed, expanded)] = replay(5, path, 3, 2, [target], stats)
    assert not fixed and expanded == {(31, 1), (31, 5)}
    assert stats['filled contact'] and stats['strict decision gains']
    print('contact and path checks', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
