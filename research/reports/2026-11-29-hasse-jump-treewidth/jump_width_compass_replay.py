"""Check a fixed profile by naming bags and inferring all missing positions.

At each retained position a component not meeting the boundary is neutral.
The same component can be neutral at *several* positions. All other missing
names get the direction of a boundary vertex. Compare this local test with
explicit private subsets and unrestricted connected placements.
"""

from collections import Counter
from functools import cache
from itertools import combinations
from random import Random

from jump_width_bulk_replay import attachments, placement, propose, sequential
from jump_width_holes_replay import components, neighbourhood
from jump_width_inherit_replay import small
from jump_width_profiles_replay import bits, forget, support


def oracle(adj, cap):
    """Width with an attachment clique, by the region and pivot recurrence."""
    @cache
    def piece(d):
        border = neighbourhood(adj, d)
        return border.bit_count() < cap and any(
            all(piece(child) for child in components(adj, d ^ v)) for v in bits(d))

    return piece


def solver(adj, boundary, cap, stats):
    private = sum(adj) ^ boundary
    piece = oracle(adj, cap)

    @cache
    def basic(mask, limit):
        result = []
        for extra in small(private, limit):
            bag = mask | extra
            neutral = 0
            mobile = []
            for part in components(adj, sum(adj) ^ bag):
                if part & boundary:
                    mobile.append(part)
                elif piece(part):
                    neutral |= part
                else:
                    stats['failed attachment'] += 1
                    break
            else:
                result.append((bag, neutral, mobile))
        return result

    def choices(mask, limit, supports):
        for bag, neutral, mobile in basic(mask, limit):
            arrows = [0] * len(supports)
            for part in mobile:
                where = [i for i, side in enumerate(supports) if part & side]
                if len(where) != 1:
                    stats['split directions'] += 1
                    break
                arrows[where[0]] |= part
            else:
                yield bag, neutral, arrows

    @cache
    def agree(bag, neutral, down, other, hidden, up):
        # Occupied at both ends in the same mode, or one arrow across.
        if down & up or (bag & hidden) or (other & neutral):
            return False
        if (down | up | (bag & other) | (neutral & hidden)) != sum(adj):
            return False
        if neighbourhood(adj, down) & up:
            stats['opposite edges'] += 1
            return False
        stats['repeated neutral'] += bool(neutral & hidden)
        return True

    def group(tree):
        mask, word, kids = tree
        states = tuple(group(c) for c in kids)
        below = tuple(support(c) & ~mask for c in kids)
        above = boundary & ~support(tree)
        # At unary copies the remaining descendants lie in a single direction.
        for limit in reversed(word):
            def extend(branches, sides):
                for bag, neutral, arrows in choices(mask, limit, (above,) + sides):
                    if all(any(agree(bag, neutral, arrow, *child) for child in options)
                           for arrow, options in zip(arrows[1:], branches)):
                        yield bag, neutral, arrows[0]
            seen = set(extend(states, below))
            below = (support(tree) & ~mask,)
            if kids:
                more = seen
                while more:
                    more = set(extend((more,), below)) - seen
                    stats['new copies'] += len(more)
                    seen.update(more)
            states = (seen,)
        return seen

    return lambda row: bool(group(row))


def trial(n, edges, size, cap, stats, rng):
    boundary = (1 << size)-1
    private = ((1 << n)-1) ^ boundary
    adj = {b: 0 for b in bits(private | boundary)}
    for x, y in edges:
        adj[x] |= y
        adj[y] |= x
    test = solver(adj, boundary, cap, stats)
    options = list(attachments(boundary, private, edges, cap))
    simple = sequential(boundary, edges, cap)
    shapes = sorted(simple)
    if n > 4 and len(shapes) > 12:
        shapes = rng.sample(shapes, 12)
    targets = {propose(t, cap, i, rng) for t in shapes for i in range(7)}
    if n <= 4 and cap <= 3:
        base = sequential(private | boundary, edges, cap)
        for v in bits(private):
            base = {forget(t, v) for t in base}
        targets.update(base)
    for target in sorted(targets):
        expected = any(placement(target, boundary, *opt) for opt in options)
        assert test(target) == expected, (n, edges, size, cap, target, expected)
        stats['targets'] += 1
        stats['yes' if expected else 'no'] += 1
    stats['trials'] += 1


def main():
    rng = Random(196930)
    stats = Counter()
    for n in range(5):
        pairs = tuple(combinations((1 << i for i in range(n)), 2))
        for code in range(1 << len(pairs)):
            edges = frozenset(e for i, e in enumerate(pairs) if code >> i & 1)
            for size in range(min(2, n)+1):
                for cap in (1, 2, 3):
                    trial(n, edges, size, cap, stats, rng)
    print('labelled through four', dict(sorted(stats.items())))
    stats = Counter()
    for n in range(5, 9):
        for _ in range(16):
            chance = rng.random()
            edges = frozenset((1 << u, 1 << v) for u, v in combinations(range(n), 2)
                              if rng.random() < chance)
            trial(n, edges, rng.choice((2, 3)), rng.choice((2, 3, 4)), stats, rng)
    assert all(stats[name] for name in ('failed attachment', 'split directions',
               'opposite edges', 'repeated neutral', 'new copies', 'yes', 'no'))
    print('seeded through eight', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
