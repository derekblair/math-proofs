"""Compress each leaf table to one message per attainable root bag.

At bag B keep just B and the components of H-B forced downwards by
boundary names in the subtree. Other components can be attached at B,
tested by a separate recursion on connected pieces. Only the comparison
with the ternary oracle enumerates all possible subtree unions.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb

from jump_leaf_catalogue_replay import shapes
from jump_leaf_segment_replay import tables
from jump_width_bulk_replay import words
from jump_width_holes_replay import adjacency, components, neighbourhood
from jump_width_profiles_replay import bits, subsets


def directions(adj, boundary, cap):
    vertices = sum(adj)
    private = tuple(bits(vertices & ~boundary))

    @cache
    def piece(c):
        # The first bag meeting c must retain all its contacts. Add just
        # one new vertex there. The remaining components are independent.
        if neighbourhood(adj, c).bit_count() >= cap:
            return False
        return any(all(piece(d) for d in components(adj, c ^ x)) for x in bits(c))

    @cache
    def spread(bag, seeds):
        return sum(c for c in components(adj, vertices ^ bag) if c & seeds)

    @cache
    def accepts(bag, forced, seen):
        """Can this message realize exactly the requested union?"""
        extra = seen & ~forced
        return (not forced & ~seen and not extra & boundary
                and not neighbourhood(adj, extra) & ~bag
                and all(piece(c) for c in components(adj, extra)))

    @cache
    def side(parent, rows):
        out = set()
        for bag, forced in rows:
            # Outside the parent, every component meeting the forced set
            # must come with it. No other optional component is needed.
            seen = forced | spread(parent, forced)
            if parent & seen & ~bag or neighbourhood(adj, seen & ~parent) & ~seen:
                continue
            if accepts(bag, forced, seen):
                out.add(seen)
        return out

    @cache
    def choices(mask, load):
        limit = min(load, cap-mask.bit_count(), len(private))
        return tuple(mask | sum(xs) for j in range(limit+1)
                     for xs in combinations(private, j))

    @cache
    def tip(mask, load):
        return frozenset((b, b) for b in choices(mask, load))

    pad = tip(0, 0)

    def merge(options, left, right):
        out = set()
        for b in options:
            for a, c in product(side(b, left), side(b, right)):
                if not a & c & ~b:
                    out.add((b, b | spread(b, (a | c) & boundary)))
                    break
        return frozenset(out)

    @cache
    def entry(mask, load, left, right, repeat):
        options = choices(mask, load)
        rows = merge(options, left, right)
        if repeat:
            fresh = rows
            while fresh:
                fresh = merge(options, fresh, pad) - rows
                rows |= fresh
                assert len(rows) <= len(options)
        return rows

    def segment(mask, word, left, right, repeat=True):
        rows = entry(mask, word[-1], left, right, repeat)
        for load in reversed(word[:-1]):
            rows = entry(mask, load, rows, pad, repeat)
        return rows

    return tip, segment, accepts, piece.cache_info


def comparison(adj, boundary, cap, stats):
    """Compare full rows, including the partial unions needed higher up."""
    vertices = sum(adj)
    tip, segment, accepts, info = directions(adj, boundary, cap)
    old_tip, old_segment = tables(adj, boundary, cap)

    @cache
    def check(messages, original):
        restored = frozenset((b, seen) for b, forced in messages
                             for seen in subsets(vertices, forced) if accepts(b, forced, seen))
        assert restored == original, (adj, boundary, cap, messages, restored ^ original)
        assert len(messages) == len({b for b, _ in original})
        stats['table pairs'] += 1
        stats['original rows'] += len(original)
        stats['messages'] += len(messages)
        stats['strict reductions'] += int(len(messages) < len(original))
        return messages, original

    def leaf(mask, load):
        return check(tip(mask, load), old_tip(mask, load))

    def fork(mask, word, left, right):
        return check(segment(mask, word, left[0], right[0]),
                     old_segment(mask, word, left[1], right[1]))

    def roots(pair):
        actual = {b for b, forced in pair[0] if accepts(b, forced, vertices)}
        assert actual == {b for b, seen in pair[1] if seen == vertices}
        return actual

    def finish():
        # Every memoized piece is an ambient component off a small bag.
        bags = sum(comb(len(adj), i) for i in range(cap+1))
        assert info().currsize <= len(adj)*bags
        stats['piece keys'] += info().currsize

    return leaf, fork, roots, finish


def catalogue(adj, boundary, cap, stats):
    leaf, fork, roots, finish = comparison(adj, boundary, cap, stats)

    @cache
    def offers(q):
        # Merge assignments only on equality of both complete outputs.
        if q is None:
            return Counter({leaf(0, 0): 1})
        mask = q[0]
        room = cap-mask.bit_count()
        if room < 0:
            return Counter()
        if len(q) == 1:
            return Counter(leaf(mask, i) for i in range(room+1))
        result = Counter()
        for left, i in offers(q[1]).items():
            for right, j in offers(q[2]).items():
                for w in words(room):
                    result[fork(mask, w, left, right)] += i*j
        return result

    for shape in shapes(boundary):
        for pair, count in offers(shape).items():
            stats['assignments'] += count
            if roots(pair):
                stats['passing assignments'] += count
    finish()
    stats['catalogues'] += 1


def through_four():
    stats = Counter()
    for n in range(5):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            adj = adjacency(n, [e for i, e in enumerate(pairs) if code >> i & 1])
            stats['graphs'] += 1
            for boundary in subsets(sum(adj), 0):
                if boundary.bit_count() <= 2:
                    for cap in (1, 2, 3):
                        catalogue(adj, boundary, cap, stats)
    assert 0 < stats['passing assignments'] < stats['assignments']
    assert stats['strict reductions'] and stats['piece keys']
    print('through four vertices', dict(sorted(stats.items())))


def nested_forks():
    stats = Counter()
    pairs = list(combinations(range(5), 2))
    for code in range(1 << len(pairs)):
        adj = adjacency(5, [e for i, e in enumerate(pairs) if code >> i & 1])
        stats['graphs'] += 1
        for cap in (2, 3):
            leaf, fork, roots, finish = comparison(adj, 7, cap, stats)
            for a, b, c in product(range(cap), repeat=3):
                child = fork(0, (2,), leaf(2, b), leaf(4, c))
                found = roots(fork(0, (2,), child, leaf(1, a)))
                stats['targets'] += 1
                stats['passing targets'] += bool(found)
                stats['root bags'] += len(found)
            finish()
    assert 0 < stats['passing targets'] < stats['targets']
    print('nested forks on five vertices', dict(sorted(stats.items())))


def prescribed_path():
    # The left component is forced and the right one is optional.
    adj = adjacency(5, [(0, 1), (1, 2), (2, 3), (3, 4)])
    tip, segment, _, _ = directions(adj, 1, 2)
    fixed = segment(0, (2,), tip(1, 1), tip(0, 0), repeat=False)
    bag = 1 << 2
    assert all(b != bag for b, _ in fixed)

    leaf, fork, roots, finish = comparison(adj, 1, 2, Counter())
    pair = fork(0, (2,), leaf(1, 1), leaf(0, 0))
    assert {d for b, d in pair[0] if b == bag} == {0b00111}
    assert {f for b, f in pair[1] if b == bag} == {0b00111, 0b11111}
    assert bag in roots(pair)
    finish()
    print('prescribed path root requires repetition, one message restores both rows')


def paths():
    stats = Counter()
    for n in range(5, 9):
        # A path between the two boundary names needs repeated unit steps.
        order = [0, *range(2, n), 1]
        adj = adjacency(n, zip(order, order[1:]))
        leaf, fork, roots, finish = comparison(adj, 3, 2, stats)
        child = fork(0, (2,), leaf(2, 1), leaf(0, 0))
        assert roots(fork(1, (1,), child, leaf(0, 0))) == {1, 5}
        tip, segment, accepts, _ = directions(adj, 3, 2)
        fixed = segment(0, (2,), tip(2, 1), tip(0, 0), repeat=False)
        top = segment(1, (1,), fixed, tip(0, 0), repeat=False)
        assert not any(accepts(b, forced, sum(adj)) for b, forced in top)
        finish()
        stats['strict decision gains'] += 1
    print('paths on five through eight vertices', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    through_four()
    nested_forks()
    prescribed_path()
    paths()
