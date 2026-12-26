"""Find a short list of independent sets rejecting all unwanted row tuples.

The list is a hint. Lean checks membership in the original enumeration and
covers every tuple surviving the shorter list, including any false positives.
"""
from collections import defaultdict
from itertools import combinations

from floor_extensions import independent_sets
from tight_chain import pair_leaves


def cover(sets, k, d, rejected):
    # A k-set is already tested on every pair. A smaller set of size i
    # can reject a tuple only if some k+2-i rows all miss it.
    masks = [a for size in range(max(0, k+2-d), k) for a in sorted(sets[size])]
    groups = defaultdict(int)
    for j, a in enumerate(masks):
        groups[a.bit_count()] |= 1 << j
    hits = [0] * len(masks)
    misses = {}
    for i, xs in enumerate(rejected):
        for x in xs:
            if x not in misses:
                misses[x] = sum(1 << j for j, a in enumerate(masks) if not a & x)
        bad = 0
        for size, bits in groups.items():
            for subset in combinations(xs, k+2-size):
                common = bits
                for x in subset:
                    common &= misses[x]
                bad |= common
        assert bad
        while bad:
            bit = bad & -bad
            hits[bit.bit_length()-1] |= 1 << i
            bad ^= bit
    # Greedy set cover, with deterministic ties in (size, mask) order.
    uncovered = (1 << len(rejected))-1
    chosen = []
    while uncovered:
        j = max(range(len(hits)), key=lambda i: (hits[i] & uncovered).bit_count())
        assert hits[j] & uncovered
        chosen.append((masks[j], masks[j].bit_count()))
        uncovered &= ~hits[j]
    return chosen


def witnesses(g, k, d, t, accepted):
    sets = independent_sets(g, k)
    leaves = set(pair_leaves(sets, k, d, t))
    assert set(accepted) <= leaves
    return cover(sets, k, d, leaves.difference(accepted))


def chunks(g, k, d, t, accepted):
    """Never split a first mask. Zero at the right means no upper bound."""
    assert d > 0
    sets = independent_sets(g, k)
    groups = defaultdict(list)
    for xs in pair_leaves(sets, k, d, t):
        groups[xs[0]].append(xs)
    lo, kept, rejected = 0, [], []
    for mask, leaves in sorted(groups.items()):
        good = [xs for xs in leaves if xs in accepted]
        bad = [xs for xs in leaves if xs not in accepted]
        if (kept or rejected) and (len(kept)+len(good) > 96 or len(rejected)+len(bad) > 2048):
            yield lo, mask, sorted(kept), cover(sets, k, d, rejected)
            lo, kept, rejected = mask, [], []
        kept.extend(good)
        rejected.extend(bad)
    yield lo, 0, sorted(kept), cover(sets, k, d, rejected)
