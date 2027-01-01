"""Test the two ranges of allowed loads on a common adhesion bound.

Check slack transfer by counts, then run the actual rounded closure,
including first derivations, hidden branches and witness reconstruction.
Independent checks use elimination, a complementary leaf test and an
explicit linked optimum. An arbitrary outgoing shape can disappear.
"""

from collections import Counter
from functools import cache, partial
from itertools import product

from jump_leaf_dual_replay import (binary, dominates, induced, materialize, paired,
                                   solver, vertices)
from jump_leaf_guide_replay import check, pairs
from jump_pair_projection_replay import treewidth
from jump_width_loads_replay import first_pair
from jump_width_profiles_replay import bits, shape, subsets, typical


def upward(a, cap, mask, load):
    room = cap - mask.bit_count()
    assert 0 <= load <= room
    return load if load <= a else max(load, room-a)


@cache
def alphabet(a, room):
    return tuple(p for p in range(room+1) if min(p, room-p) <= a)


def sparse_words():
    # Visit the full prefix tree of reduced words, without a length cutoff.
    # For each extension compare shortening by ranks with shortening at
    # the actual loads. A separate interval scan checks irreducibility.
    letters = alphabet(3, 128)
    assert letters == (0, 1, 2, 3, 125, 126, 127, 128)
    n = len(letters)
    pending = [()]
    longest = count = 0
    while pending:
        prefix = pending.pop()
        for x in range(n):
            ranks = prefix + (x,)
            loads = tuple(letters[i] for i in ranks)
            reduced = typical(ranks)
            assert typical(loads) == tuple(letters[i] for i in reduced)
            if ranks == reduced:
                assert first_pair(loads) == loads
                assert len(ranks) < 2*n
                pending.append(ranks)
                longest = max(longest, len(ranks))
                count += 1
    assert longest == 2*n-1 and count <= n*4**n
    print('room 128, eight symbols', count, 'typical words, maximum length', longest)


def arithmetic():
    stats = Counter()
    for a in range(5):
        for room in (*range(13), 128):
            allowed = alphabet(a, room)
            assert len(allowed) <= 2*a+2
            for p in range(room+1):
                assert upward(a, room, 0, p) == min(v for v in allowed if v >= p)
                stats['ceilings'] += 1

        # m names at the local bag, x and y in the child private sets,
        # z outside the entire current guide subtree. Allow every mask
        # size independently, even when the incident adhesions overlap.
        for m, x, y, z in product(range(13), repeat=4):
            size = m+x+y+z
            if size > 12:
                continue
            for c0, c1, c2 in product(range(min(m, a)+1), repeat=3):
                cuts = ((m-c0+x+y, c0, z), (x, c1, size-x-c1), (y, c2, size-y-c2))
                if any(min(p, q) > a-c for p, c, q in cuts):
                    continue
                assert (x > a) + (y > a) <= (cuts[0][0] > a)
                for cap in (*range(max(size, 1), 13), 128):
                    target = tuple(p if p <= a else cap-c-q for p, c, q in cuts)
                    for (p, c, q), b in zip(cuts, target):
                        assert p <= b and b in alphabet(a, cap-c)
                    # The largest child demands suffice by monotonicity.
                    # Also check omission of either or both at this copy.
                    for l, r in product({0, target[1]}, {0, target[2]}):
                        assert m+l+r <= cap
                        raw = m-c0+l+r
                        stored = upward(a, cap, (1 << c0)-1, raw)
                        assert raw <= stored <= target[0]
                        stats['local charges'] += 1
                        stats['strict increases'] += int(raw < stored)
                    stats['linked tuples'] += 1
                    stats['positive slack from child'] += int(max(x, y) > a and cap > size)

    # Without linkedness two children can both claim the same slack.
    assert 3+3 <= 8 < 2*upward(2, 8, 0, 3)
    # An edge-specific threshold need not preserve the induction target.
    assert upward(1, 8, 0, 2) > upward(2, 8, 0, 2)
    print('local counts through twelve, bounds zero through four', dict(sorted(stats.items())))


def linked(bag, universe, edges):
    """Check every ordered separation, including nonminimal separators."""
    for cut in subsets(universe, 0):
        for left in subsets(universe ^ cut, 0):
            right = universe ^ cut ^ left
            if any(e & left and e & right for e in edges):
                continue
            if min((left & bag).bit_count(), (right & bag).bit_count()) > (cut & ~bag).bit_count():
                return False
    return True


@cache
def optimum(n, edges):
    return treewidth(n, [tuple(x.bit_length()-1 for x in bits(e)) for e in edges])


def allowed(profile, cap):
    mask, word, children = profile
    assert all(p in alphabet(2, cap-mask.bit_count()) for p in word)
    for child in children:
        allowed(child, cap)


def decision(visit, guide, edges, cap, stats):
    u = vertices(guide)
    n = u.bit_count()
    assert u == (1 << n)-1
    check(guide, u, edges, n)
    out = visit(guide, edges, cap, 0)
    expected = optimum(n, edges) < cap
    assert bool(out) == expected
    for profile, proof in out.items():
        allowed(profile, cap)
        check(binary(materialize(proof)), u, edges, cap)
    stats['decisions'] += 1
    stats['accepted'] += int(expected)
    return expected


def fork_profile(centre, terminal):
    return (0, (0, centre), ((1, (terminal,), ()), (2, (terminal,), ())))


def dense():
    stats = Counter()
    visit = solver(stats, partial(upward, 2))
    guide = (3, (127,), (131,))
    core = pairs(127) - {3}
    # A seven-clique minus edge 01 and a vertex adjacent to any
    # subset of the two ends. Both contacts raise its width by one.
    for near in range(4):
        edges = core | {x | 128 for x in bits(near)}
        assert optimum(8, edges) == 5 + int(near == 3)
        for cap in range(5, 9):
            accepted = decision(visit, guide, edges, cap, stats)
            table = visit(guide[1], core, cap, 3)
            for profile in table:
                allowed(profile, cap)
            assert paired(table, 131, induced(edges, 131), 3, cap, stats) == accepted

    # Construct a full optimum for the case of both contacts and verify
    # the bag condition directly. The parent has slack two at its fork
    # and one at the terminals. Its two private parts there have sizes
    # five and one. The left inflated target therefore has loads 7,6,6.
    edges = core | {129, 130}
    tree = (252, (253,), (254,))
    check(tree, 255, edges, optimum(8, edges)+1)
    assert all(linked(b, 255, edges) for b in (252, 253, 254))
    target = (0, (7,), ((1, (6,), ()), (2, (6,), ())))
    left = visit(guide[1], core, 8, 3)
    stored = fork_profile(6, 5)
    assert stored in left and shape(stored) == shape(target) and dominates(stored, target)
    assert stats['rounded witness steps'] and stats['dual hits'] < stats['dual probes']
    print('almost complete core, four neighbourhoods', dict(sorted(stats.items())))


def chain():
    stats, exact_stats = Counter(), Counter()
    visit = solver(stats, partial(upward, 2))
    unrounded = solver(exact_stats)
    guide = (31,)
    core = frozenset(x | y for x in bits(3) for y in bits(28))
    for i in range(4):
        # Observe the whole outgoing table before attaching the next
        # common neighbour. The last observation uses eight vertices.
        edges = core | {x | y for x in bits(3) for y in bits(vertices(guide) & ~31)}
        exact = unrounded(guide, edges, 8, 3)
        rounded = visit(guide, edges, 8, 3)
        for profile in rounded:
            allowed(profile, 8)
        split = fork_profile(3+i, 3+i)
        assert split in exact
        if i < 3:
            assert fork_profile(6+i, 5+i) in rounded
        else:
            assert not any(shape(p) == shape(split) for p in rounded)
            assert (len(exact), len(rounded)) == (22, 6)
            break
        guide = (3, guide, ((32 << i) | 3,))

    # Keep the K(2,3) leaf, varying each of the three further private
    # neighbourhoods independently. Check every capacity up to n.
    for contacts in product(range(4), repeat=3):
        edges = core | {x | (32 << j) for j, near in enumerate(contacts) for x in bits(near)}
        for cap in range(1, 9):
            decision(visit, guide, edges, cap, stats)
    assert stats['rounded first derivations'] and stats['rounded witness steps']
    print('four leaves, 64 neighbourhood triples', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    arithmetic()
    sparse_words()
    dense()
    chain()
