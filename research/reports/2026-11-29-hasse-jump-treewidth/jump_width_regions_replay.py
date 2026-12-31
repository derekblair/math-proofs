"""Count only selected separator triples and check coverage via binary cuts.

A leaf block is an arbitrary set of names. The crossing edges of each
layout cut are covered by at most b vertices. Use a separate small guide
to count and unrank. Exhaustive comparisons never supply lists to the DP.
"""

from collections import Counter
from functools import cache
from itertools import combinations

from jump_width_census_replay import census
from jump_width_completion_replay import exact_width, measure
from jump_width_guide_replay import guide
from jump_width_holes_replay import adjacency, components, neighbourhood
from jump_width_inherit_replay import small, tape
from jump_width_profiles_replay import bits, subsets
from jump_width_select_replay import passes, splits, stream


def layout(adj, b, p):
    """Exhaustive independent recognition by binary splits, only for tests."""
    full = sum(adj)

    @cache
    def visit(d):
        if not any(not neighbourhood(adj, d & ~x) & ~(d | x) for x in small(full, b)):
            return None
        if d.bit_count() <= p:
            return (d,)
        for a in subsets(d, d & -d):
            if a != d and visit(a) and visit(d ^ a):
                return visit(a) + visit(d ^ a)
        return None

    return visit(full)


def count(adj, tree, live, k, blocks, b, stats, check=True):
    """Large sets are in range of a unique block. Skip empty rank intervals."""
    split = min(3*b, k)
    total = census(adj, tree, live, split)
    cuts = {s for s, _, _ in census(adj, tree, live, split, True)}
    if split < k:
        for c in blocks:
            opts = dict(region=c, outside=b)
            high = census(adj, tree, live, k, **opts)
            low = census(adj, tree, live, split, **opts)
            total += high - low
            assert high >= low
            # This small replay filters ranks after unranking. The paper
            # can also start directly in the matching root count classes.
            if high > low:
                for s, _, _ in census(adj, tree, live, k, True, **opts):
                    if s.bit_count() > split:
                        cuts.add(s)
    if check:
        want = {}
        for s in small(live, k):
            f = sum(neighbourhood(adj, c) & live == s for c in components(adj, live ^ s))
            if f >= 2:
                if s.bit_count() <= split or any((s & ~d).bit_count() <= b for d in blocks):
                    want[s] = f*(f-1)
                else:
                    stats['omitted'] += 1
        assert set(want) == cuts and total == sum(want.values())
    stats['weighted'] += total
    stats['queries'] += 1
    return cuts


def test_small():
    stats = Counter()
    for n in range(5):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if code >> i & 1]
            adj = adjacency(n, edges)
            full = sum(adj)
            tree = guide(n, edges, 1)
            for region in subsets(full, 0):
                for limit in range(n+1):
                    live = full if limit % 2 else (full & ~(region & -region))
                    opts = dict(region=region, outside=limit)
                    triples = list(census(adj, tree, live, n, True, **opts))
                    actual = census(adj, tree, live, n, **opts)
                    want = set()
                    for s in subsets(live, 0):
                        if (s & ~region).bit_count() <= limit:
                            sides = [d for d in components(adj, live ^ s)
                                     if neighbourhood(adj, d) & live == s]
                            want.update((s, a, b) for a in sides for b in sides if a != b)
                    assert actual == len(triples) == len(want) and set(triples) == want
                    stats['restricted triples'] += actual
                    stats['restricted queries'] += 1
    # A join with a separator name in both children. Charge it only at
    # the final forget, with 0, 1 and 2 vertices allowed outside the block.
    adj = adjacency(6, [(i, j) for i in range(2) for j in range(2, 6)])
    tree = (3, tuple((3 | v, ()) for v in bits(60)))
    for region in (0, 1, 3):
        for limit in range(3):
            result = census(adj, tree, 63, 2, region=region, outside=limit)
            assert result == (12 if (3 ^ region).bit_count() <= limit else 0)
            stats['forced joins'] += 1
    print('arbitrary regions through four, forced joins', dict(sorted(stats.items())))


def test_layout():
    stats = Counter()
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if code >> i & 1]
            adj = adjacency(n, edges)
            width = exact_width(n, edges)
            guide_tree = guide(n, edges, 1)
            tests = list(splits(adj))
            linked = [s for s in subsets(sum(adj), 0) if passes(s, tests)]
            for b, p in ((0, 2), (1, 2), (1, 3), (2, 1)):
                blocks = layout(adj, b, p)
                if not blocks:
                    stats['missing'] += 1
                    continue
                stats['layouts'] += 1

                def near(s):
                    return s.bit_count() <= 3*b or any((s & ~d).bit_count() <= b for d in blocks)

                assert all(near(s) for s in linked)
                stats['linked'] += len(linked)
                stats['descents'] += sum(s.bit_count() > 3*b for s in linked)

                def offer(live, budget):
                    return count(adj, guide_tree, live, budget, blocks, b, stats)
                rows = stream(adj, list(adj), width, offer, near, stats)
                assert measure(n, edges, tape(adj, rows)) == width
    print('all graphs through five, four parameter pairs', dict(sorted(stats.items())))


def test_arms():
    stats = Counter()
    for arms, length in ((7, 3), (8, 5), (10, 8)):
        edges, blocks = [], [1, 2]
        for i in range(arms):
            start = 2+i*(length-1)
            path = [0] + list(range(start, start+length-1)) + [1]
            edges.extend(zip(path, path[1:]))
            blocks.append(sum(1 << x for x in path[1:-1]))
        n = 2+arms*(length-1)
        tree = guide(n, edges, 2)
        # Each entire arm is a block. For cuts respecting blocks, the two
        # terminal vertices cover every crossing edge.
        adj = adjacency(n, edges)
        full = sum(adj)
        raw = census(adj, tree, full, arms)
        cuts = count(adj, tree, full, arms, blocks, 2, stats, check=False)
        chosen = census(adj, tree, full, 6)
        assert all(c.bit_count() <= 6 for c in cuts)
        assert raw - chosen == 2*(length-1)**arms
        print('arms, length, unrestricted, retained', arms, length, raw, chosen)
    print('selected masses', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    test_small()
    test_layout()
    test_arms()
