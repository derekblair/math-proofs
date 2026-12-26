"""Find a short list of independent sets rejecting all unwanted row tuples.

The list is a hint. Lean checks membership in the original enumeration and
covers every tuple surviving the shorter list, including any false positives.
"""
from floor_extensions import independent_sets
from tight_chain import pair_leaves


def witnesses(g, k, d, t, accepted):
    sets = independent_sets(g, k)
    # Smaller sets cannot overflow. A k-set is already tested on every pair.
    masks = [a for size in range(max(0, k+2-d), k) for a in sorted(sets[size])]
    hits = [0] * len(masks)
    rejected = 0
    left = set(accepted)
    for xs in pair_leaves(sets, k, d, t):
        if xs in left:
            left.remove(xs)
            continue
        for j, a in enumerate(masks):
            if a.bit_count() + sum(not a & x for x in xs) > k+1:
                hits[j] |= 1 << rejected
        rejected += 1
    assert not left
    # Greedy set cover, with deterministic ties in (size, mask) order.
    uncovered = (1 << rejected)-1
    chosen = []
    while uncovered:
        j = max(range(len(hits)), key=lambda i: (hits[i] & uncovered).bit_count())
        assert hits[j] & uncovered
        chosen.append((masks[j], masks[j].bit_count()))
        uncovered &= ~hits[j]
    return chosen
