"""Compare complementary root unions with elimination after root completion.

Keep the two entire row sets together at every subtree of a clean shape.
Only at the top require coverage of each side and take unions of the
possible roots. The elimination oracle sees neither the split nor the rows.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product

from jump_leaf_adhesion_replay import graph, induced
from jump_leaf_catalogue_replay import shapes
from jump_leaf_guide_replay import pairs, width
from jump_leaf_segment_replay import tables
from jump_leaf_targets_replay import assignments
from jump_width_bulk_replay import words
from jump_width_profiles_replay import subsets


@cache
def side(u, edges, boundary, cap):
    return tables(graph(u, edges), boundary, cap)


@cache
def complementary(room):
    return tuple((w, tuple(room-i for i in w)) for w in words(room))


def joint(l, r, edges, cap, stats):
    boundary = l & r
    tip_l, step_l = side(l, induced(l, edges), boundary, cap)
    tip_r, step_r = side(r, induced(r, edges), boundary, cap)

    @cache
    def extend(mask, first, second):
        found = Counter()
        for w, spare in complementary(cap-mask.bit_count()):
            x = step_l(mask, w, first[0], second[0])
            y = step_r(mask, spare, first[1], second[1])
            found[x, y] += 1
        return found

    @cache
    def layer(q):
        if q is None:
            # Padding has no private space even on the complement side.
            return {(tip_l(0, 0), tip_r(0, 0)): 1}
        mask = q[0]
        room = cap-mask.bit_count()
        if room < 0:
            return {}
        if len(q) == 1:
            # A real terminal, even with empty mask, divides the whole room.
            return Counter((tip_l(mask, i), tip_r(mask, room-i)) for i in range(room+1))
        out = Counter()
        for first, a in layer(q[1]).items():
            for second, b in layer(q[2]).items():
                for pair, count in extend(mask, first, second).items():
                    out[pair] += a*b*count
        return out

    answer = set()
    for q in shapes(boundary):
        groups = layer(q)
        assert sum(groups.values()) == assignments(q, cap)
        for (rows_l, rows_r), count in groups.items():
            left = [x for x, seen in rows_l if seen == l]
            right = [y for y, seen in rows_r if seen == r]
            stats['paired row classes'] += 1
            stats['paired assignments'] += count
            if left and right:
                stats['passing assignments'] += count
            for x, y in product(left, right):
                assert x & boundary == y & boundary == q[0]
                assert (x | y).bit_count() <= cap
                answer.add(x | y)
    return answer


def verify(l, r, edges, stats):
    full = l | r
    n = full.bit_count()
    assert full == (1 << n)-1 and edges <= pairs(l) | pairs(r)
    # A prescribed root is possible iff making it a clique fits.
    # Any bag hosting that clique can receive an exact copy of the root.
    forced = {b: width(n, edges | pairs(b)) for b in subsets(full, 0)}
    stats['graph and split pairs'] += 1
    for cap in range(1, 4):
        expected = {b for b, w in forced.items() if w < cap}
        actual = joint(l, r, edges, cap, stats)
        assert actual == expected, (l, r, edges, cap, actual, expected)
        stats['trials'] += 1
        stats['root membership checks'] += len(forced)
        stats['feasible roots'] += len(expected)
        stats['infeasible widths'] += int(not expected)
        stats['empty side'] += int(not l or not r)
        stats['empty boundary'] += int(not l & r)
        stats['both private at nonempty boundary'] += int(bool(l & r and l & ~r and r & ~l))
        if expected and forced[l & r] >= cap:
            stats['lost by completing intersection'] += 1
            stats['lost with intersection fitting'] += int((l & r).bit_count() <= cap)


def main():
    stats = Counter()
    # For each ordered split size put common names first, then the
    # private left names, then the private right names. Relabelling
    # suffices to reach every other split. Use all permitted edge sets.
    for n in range(5):
        for a in range(min(2, n)+1):
            for left_size in range(a, n+1):
                l = (1 << left_size)-1
                r = ((1 << n)-1) ^ (l & ~((1 << a)-1))
                possible = sorted(pairs(l) | pairs(r))
                for size in range(len(possible)+1):
                    for es in combinations(possible, size):
                        verify(l, r, frozenset(es), stats)
                side.cache_clear()
    assert all(stats[key] for key in ('empty side', 'empty boundary', 'infeasible widths',
                                      'both private at nonempty boundary',
                                      'lost with intersection fitting'))
    print('through four, boundary at most two, canonical splits', dict(sorted(stats.items())))

    # In K(2,4) the two private singletons agree on the mask and both
    # are possible roots. Their union fits but forcing that pair as a
    # root creates a four-clique minor. The targets must be paired.
    l, r = 15, 51
    edges = frozenset(x | y for x in (1, 2) for y in (4, 8, 16, 32))
    extra = Counter()
    roots = joint(l, r, edges, 3, extra)
    assert roots == {b for b in subsets(63, 0) if width(6, edges | pairs(b)) < 3}
    assert 4 in roots and 16 in roots and 20 not in roots
    print('K(2,4), capacity three', len(roots), 'of 64 possible subsets',
          dict(sorted(extra.items())))

    # No edge coverage. Two separate singletons pass at width zero,
    # although the edge between them rules out every global root.
    edges = frozenset({3})
    assert joint(1, 2, edges, 1, Counter()) == {0, 1, 2}
    assert width(2, edges) == 1
    print('missing crossing edge control passed')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
