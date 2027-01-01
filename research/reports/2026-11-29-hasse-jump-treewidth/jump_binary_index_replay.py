"""Check binary prefix indexing against sorted families and binomial ranks."""

from bisect import bisect_left
from collections import Counter
from itertools import combinations, product, zip_longest
from math import comb

from jump_orientation_replay import feasible
from jump_required_subsets_signed_replay import cover_reduction
from jump_slot_machine_replay import flags


def encode(n, width=0):
    return tuple(bool(n & (1 << i)) for i in range(max(width, n.bit_length())))


def value(word):
    return sum(1 << i for i, b in enumerate(word) if b)


def scan(x, y):
    """Binary.scan uses low bits first, with implicit zero extension."""
    carry, le = False, True
    digits = []
    for u, v in zip_longest(x, y, fillvalue=False):
        total = u + v + carry
        digits.append(total % 2 == 1)
        carry = total >= 2
        le = (v and le) if u else (v or le)
    return tuple(digits) + (carry,), le


def walk(m, count, payload, ranking, padded, stats):
    prefix, lower = (), ()
    before = stats["queries"]
    for k in range(m):
        zero = count(prefix + (False,))
        stats["queries"] += 1
        stats["zero answers"] += zero == 0
        stats["max answer bits"] = max(stats["max answer bits"], zero.bit_length())
        answer = encode(zero, m + 1 if padded else 0)
        assert len(answer) <= m + 1
        boundary, _ = scan(lower, answer)
        assert len(boundary) == max(len(lower), len(answer)) + 1
        assert value(boundary) == value(lower) + zero
        if ranking:
            right = payload[k]
        else:
            _, right = scan(boundary, payload)
            assert right == (value(boundary) <= value(payload))
            stats["positive ties"] += zero > 0 and value(boundary) == value(payload)
        if right:
            lower = boundary
        prefix += (right,)
        assert len(prefix) == k + 1 and len(lower) <= m + 1 + len(prefix)
        stats["max lower width"] = max(stats["max lower width"], len(lower))
    assert stats["queries"] - before == m
    stats["runs"] += 1
    return prefix, value(lower)


def round_trip(word, index, count, stats):
    m = len(word)
    for padded in (False, True):
        target = encode(index, m + 1 if padded else 0)
        assert walk(m, count, target, False, padded, stats) == (word, index)
        assert walk(m, count, word, True, padded, stats) == (word, index)
    stats["valid indices"] += 1


def small_orders():
    stats = Counter()
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        graphs = {cover_reduction(n, [e for e, b in zip(pairs, bits) if b])
                  for bits in product((False, True), repeat=len(pairs))}
        for graph in sorted(graphs):
            stats["orders"] += 1
            family = feasible(n, set(graph))
            for j in range(n + 1):
                words = sorted(flags(n, s) for s in family if len(s) == j)
                assert len(words) == len(set(words))
                stats["classes"] += 1
                stats["empty classes"] += not words

                def count(prefix):
                    return sum(w[:len(prefix)] == prefix for w in words)

                for index, word in enumerate(words):
                    round_trip(word, index, count, stats)

                # At the excluded upper endpoint, every comparison goes right.
                # This tests the total function without assuming a valid selection.
                last = (True,) * (2*n)
                result = walk(2*n, count, encode(len(words)), False, False, stats)
                assert result == (last, bisect_left(words, last))
                stats["out of range"] += 1
    assert stats["orders"] == 408 and stats["valid indices"] == 2812
    assert stats["positive ties"] and stats["zero answers"]
    print("small orders", dict(sorted(stats.items())))


def chain():
    # Every subset of the 144 covers is feasible. Each chosen cover sets two
    # consecutive bits between the two permanently empty end slots.
    size, chosen = 144, 72
    m = 2 * (size + 1)
    total = comb(size, chosen)

    def count(prefix):
        if prefix[0] or (len(prefix) == m and prefix[-1]):
            return 0
        fixed = prefix[1::2][:size]
        if any(a != b for a, b in zip(fixed, prefix[2::2])):
            return 0
        needed = chosen - sum(fixed)
        return comb(size - len(fixed), needed) if needed >= 0 else 0

    stats = Counter()
    indices = set()
    for positions in (range(72), range(72, 144), range(1, 73), (0, *range(73, 144)),
                      range(0, 144, 2), range(1, 144, 2)):
        selection = {(i, i + 1) for i in positions}
        word = flags(size + 1, selection)
        # Reflect the positions to use the closed colexicographic rank formula.
        reflected = sorted(size - 1 - i for i in positions)
        index = sum(comb(x, j) for j, x in enumerate(reflected, 1))
        indices.add(index)
        round_trip(word, index, count, stats)
    assert {0, total//2 - 1, total//2, total - 1} <= indices
    assert stats["max answer bits"] == total.bit_length() > 128
    print("145-vertex chain", total, dict(sorted(stats.items())))


if __name__ == "__main__":
    small_orders()
    chain()
