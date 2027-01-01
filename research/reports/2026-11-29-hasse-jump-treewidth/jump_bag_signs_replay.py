"""Check local bag identities by restricting all global weak orders.

Each sheet starts with the common bag. Relabeling the vertices gives all
other overlaps of the same sizes. The right sheet can also be held fixed
as a larger set of visible pins.
"""

from collections import Counter, defaultdict
from functools import cache

from jump_required_subsets_signed_replay import weak_orders


@cache
def code(ranks):
    return tuple(sum(y <= x for y in ranks) for x in ranks)


@cache
def by_bag(size, shared):
    groups = defaultdict(list)
    for ranks in weak_orders(size):
        groups[code(ranks[:shared])].append(code(ranks))
    return groups


def check_forget(n):
    if not n:
        return 0
    for ranks in weak_orders(n):
        full = code(ranks)
        reduced = code(full[:-1])
        assert reduced == code(ranks[:-1])
        factor = 1 if len(set(full)) == len(set(reduced)) else -1
        assert factor == (1 if ranks[-1] in ranks[:-1] else -1)
        assert factor * (-1) ** len(set(full)) == (-1) ** len(set(reduced))
    return len(weak_orders(n))


def check_gluing(n, shared, left_size):
    # Count actual extensions of each ordered pair before comparing signs.
    joint = Counter()
    for ranks in weak_orders(n):
        left = code(ranks[:left_size])
        right = code(ranks[:shared] + ranks[left_size:])
        joint[left, right] += (-1) ** len(set(ranks))

    right_groups = by_bag(shared + n - left_size, shared)
    pairs = 0
    for bag, lefts in by_bag(left_size, shared).items():
        pins = len(set(bag))
        for left in lefts:
            left_sign = (-1) ** (len(set(left)) - pins)
            for right in right_groups[bag]:
                pairs += 1
                right_levels = len(set(right))
                mass = joint[left, right]
                assert mass * (-1) ** pins == left_sign * (-1) ** (right_levels - pins)
                assert mass * (-1) ** right_levels == left_sign
    assert pairs == len(joint)
    return pairs


if __name__ == "__main__":
    pairs = forgets = overlaps = 0
    for n in range(7):
        forgets += check_forget(n)
        for shared in range(n + 1):
            for left_size in range(shared, n + 1):
                overlaps += 1
                pairs += check_gluing(n, shared, left_size)
    print(f"through 6 vertices, {overlaps} overlap sizes, {pairs} compatible pairs, "
          f"{forgets} forget steps")
