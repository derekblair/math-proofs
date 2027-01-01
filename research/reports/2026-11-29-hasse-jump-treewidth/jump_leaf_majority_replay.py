"""Choose a load alphabet by separating the two open sides after each mask.

Use the full graph to price the cuts, even for a table deep in the guide.
Check the majority allocation for every linked bag, then run the interior
algorithm with just the cut prices and compare with elimination.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product

from jump_leaf_dual_replay import possibilities, vertices
from jump_leaf_guide_replay import check
from jump_leaf_interior_replay import reconstruct, search
from jump_leaf_slack_replay import alphabet, optimum, upward
from jump_width_profiles_replay import bits, subsets


def cut_prices(universe, edges):
    """Delete the mask for free. Further deletions may include terminals."""
    def separates(left, right, removed):
        reached = left & ~removed
        while True:
            old = reached
            for edge in edges:
                if edge & reached and not edge & removed:
                    reached |= edge
            if old == reached:
                return not reached & right

    @cache
    def price(region, boundary, mask):
        assert not mask & ~boundary and not boundary & ~region
        left, right = region ^ boundary, universe ^ region
        for i in range((boundary ^ mask).bit_count() + 1):
            for extra in combinations(bits(universe ^ mask), i):
                if separates(left, right, mask | sum(extra)):
                    return i
        raise AssertionError('The boundary failed to separate the open sides')

    return price


def separations(universe, edges):
    """List ordered pairs of open sides by edge tests alone."""
    for left in subsets(universe, 0):
        for right in subsets(universe ^ left, 0):
            if not any(e & left and e & right for e in edges):
                yield left, right, universe ^ left ^ right


def verify_prices(guide, universe, price, cuts, stats, parent=0):
    region, boundary = vertices(guide), parent & guide[0]
    left, right = region ^ boundary, universe ^ region
    for mask in subsets(boundary, 0):
        # The cut must contain the mask. Surviving terminals must be
        # placed on their designated sides and are otherwise unrestricted.
        best = min((cut ^ mask).bit_count() for x, y, cut in cuts
                   if not mask & ~cut and not x & right and not y & left)
        assert best == price(region, boundary, mask)
        assert best <= min(price(region, boundary, 0), (boundary ^ mask).bit_count())
        stats['mask prices'] += 1
        stats['below missing names'] += best < (boundary ^ mask).bit_count()
    for child in guide[1:]:
        verify_prices(child, universe, price, cuts, stats, guide[0])


def project(guide, price, bag, cap, stats, parent=0):
    region, boundary = vertices(guide), parent & guide[0]
    mask = bag & boundary
    p = (bag & region & ~boundary).bit_count()
    q = (bag & ~region).bit_count()
    heavy = p > q
    offer = p + (cap - bag.bit_count() if heavy else 0)
    limit = price(region, boundary, mask)
    assert min(p, q) <= limit
    assert offer in alphabet(limit, cap - mask.bit_count())
    children = [project(g, price, bag, cap, stats, guide[0]) for g in guide[1:]]
    local = (bag & guide[0] & ~boundary).bit_count()
    assert p == local + sum(x for x, _, _ in children)
    assert sum(h for _, h, _ in children) <= heavy
    for charges in product(*({0, b} for _, _, b in children)):
        # Monotonicity reduces each active input to its greatest offer.
        raw = local + sum(charges)
        stored = upward(limit, cap, mask, raw)
        assert raw <= stored <= offer
        stats['local tests'] += 1
        stats['strict increases'] += raw < stored
    stats['positive ties'] += p == q and p > 0
    stats['heavy children'] += heavy and bool(boundary)
    return p, heavy, offer


def sweep():
    # One fork with three distinct incident intersections, of sizes 2, 2, 1.
    guide = (5, (7, (11,), (20,)), (37,))
    universe = vertices(guide)
    possible = sorted(possibilities(guide))
    check(guide, universe, possible, 6)
    stats = Counter()
    for code in range(1 << len(possible)):
        edges = frozenset(e for i, e in enumerate(possible) if code >> i & 1)
        price = cut_prices(universe, edges)
        cuts = tuple(separations(universe, edges))
        verify_prices(guide, universe, price, cuts, stats)
        stats['graphs'] += 1
        for bag in subsets(universe, 0):
            if all(min((bag & x).bit_count(), (bag & y).bit_count())
                   <= (cut & ~bag).bit_count() for x, y, cut in cuts):
                project(guide, price, bag, 8, stats)
                stats['linked bags'] += 1

        if any(x and y and not cut for x, y, cut in cuts):
            continue
        stats['connected graphs'] += 1
        visit = search(price, stats)
        width = optimum(6, edges)
        for cap in (1, 2, 3, 6):
            table = visit(guide, edges, cap)
            assert bool(table.roots) == (width < cap), (edges, cap)
            stats['decisions'] += 1
            if table.roots:
                reconstruct(table, guide, price, cap, stats)
                stats['witnesses'] += 1
        visit.cache_clear()
    assert all(stats[k] for k in ('positive ties', 'heavy children', 'strict increases',
                                  'below missing names', 'rounded interior steps'))
    assert 0 < stats['witnesses'] < stats['decisions']
    print('nested guide on six names', dict(sorted(stats.items())))


def compare():
    # Two common neighbours of 0,1 in the left subtree. Both outside
    # vertices contact just 0. Masking 0 disconnects the two open sides.
    guide = (3, (3, (7,), (11,)), (51,))
    edges = frozenset({5, 6, 9, 10, 17, 33})
    check(guide, 63, edges, 6)
    assert optimum(6, edges) == 2
    price = cut_prices(63, edges)
    assert [price(15, 3, mask) for mask in range(4)] == [1, 0, 1, 0]
    cap = 6
    totals = []
    for rule in (2, price):
        stats = Counter()
        table = search(rule, stats)(guide, edges, cap)
        reconstruct(table, guide, rule, cap, stats)
        totals.append((stats['states'], stats['retained records']))
    assert totals[1][0] < totals[0][0]
    assert len(alphabet(price(15, 3, 1), cap-1)) == 2 < len(alphabet(2, cap-1))
    print('common bound and mask cuts, states and retained records', totals)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    compare()
    sweep()
