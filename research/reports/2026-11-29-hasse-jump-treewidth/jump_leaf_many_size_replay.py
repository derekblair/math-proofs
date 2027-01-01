"""Count full incoming records with their slots and replay padded blocks.

The count keeps duplicate scripts. Each slot list includes the inactive
choice. The second test uses actual sets of names for the private parts
and rounds with the least numerical price allowed by the two side counts.
It does not assume these numbers are minimum cuts of a particular graph.
"""

from collections import Counter
from functools import cache, reduce
from itertools import product
from math import prod
from operator import or_

from jump_leaf_edits_replay import budget, words
from jump_leaf_slack_replay import alphabet, upward


@cache
def word_lengths(mu, room):
    return Counter(map(len, words(mu, room)))


def choices(a, cap, mu, stats):
    @cache
    def count(mask, d):
        if d == 0:
            return 0, 0, 0
        room = max(0, cap - mask.bit_count())
        heads = len(alphabet(mu, room))
        total = 2 * heads
        longest = 2
        for i in range(a):
            for other in mask | (1 << i), mask & ~(1 << i):
                n, s, hi = count(other, d-1)
                heads += n
                total += s
                longest = max(longest, hi)
        # Each word letter creates a fork. Its other child is empty
        # except at the last letter of a two-child instruction.
        lengths = word_lengths(mu, room)
        for size, mult in lengths.items():
            n, s, hi = count(mask, d-1)
            if n:
                heads += mult * n
                total += mult * (s + 2*size*n)
                longest = max(longest, hi + 2*size)
            for j in range(d):
                nl, sl, ml = count(mask, j)
                nr, sr, mr = count(mask, d-1-j)
                if nl and nr:
                    heads += mult * nl * nr
                    total += mult * (sl*nr + sr*nl + nl*nr*(2*size-2))
                    longest = max(longest, ml+mr+2*size-2)
        assert longest <= 1 + d*(8*mu+8)
        assert total <= longest * heads
        stats['subproblems'] += 1
        return heads, total, longest

    heads, total, longest = count(0, budget(a))
    assert heads <= 2**(50*(a+1)**3)
    assert total <= 2**(90*(a+1)**3)
    stats['directories'] += 1
    stats['max slots'] = max(stats['max slots'], longest)
    count.cache_clear()
    return heads, total


def many(stats):
    for cap in range(4):
        edges = [(a, *choices(a, cap, mu, stats))
                 for a in range(4) for mu in range(a+1)]
        for m in range(5):
            for inputs in product(edges, repeat=m):
                out, heads, _ = edges[(sum(a for a, _, _ in inputs)+m) % len(edges)]
                bag = max([out, *(a for a, _, _ in inputs)])
                actual = 4**bag * heads * prod(s for _, _, s in inputs)
                units = bag + (out+1)**3 + sum((a+1)**3 for a, _, _ in inputs)
                assert actual <= 2**(90*units)
                stats['products'] += 1


def blocks(stats):
    # A child may have no private name or one appearing on any
    # nonempty subinterval of a block of one to three bags.
    options = [(d, start, end) for d in range(1, 4)
               for start in range(d) for end in range(start, d)]
    options.append((1, 1, 0))
    local = 3
    for m in range(5):
        for case in product(options, repeat=m):
            rows = []
            for i, (d, start, end) in enumerate(case):
                bit = 1 << (2+i)
                rows.append([(i % 4) | (bit if start <= j <= end else 0)
                             for j in range(d)])
            length = max(map(len, rows), default=1)
            assert length-1 <= sum(len(r)-1 for r in rows)
            merged = [reduce(or_, (r[min(j, len(r)-1)] for r in rows), local)
                      for j in range(length)]
            for r in rows:
                assert all(v & ~merged[j] == 0 for j, v in enumerate(r))
            for j in range(length):
                for k in range(j, length):
                    assert all(merged[j] & merged[k] & ~v == 0 for v in merged[j:k+1])
            stats['blocks'] += 1
            stats['padded'] += any(len(r) < length for r in rows)
            for exterior, slack in product(range(2), (0, 3)):
                masks = [i % 4 for i in range(m)]
                private = [max((v & ~local).bit_count() for v in r) for r in rows]
                size = local.bit_count() + sum(private) + exterior
                cap = size + slack
                charges = []
                for p, mask in zip(private, masks):
                    q = size - p - mask.bit_count()
                    value = p + slack*(p > q)
                    assert value in alphabet(min(p, q), cap-mask.bit_count())
                    charges.append(value)
                for out in range(4):
                    p = size - exterior - out.bit_count()
                    raw = (local & ~out).bit_count() + sum(charges)
                    rounded = upward(min(p, exterior), cap, out, raw)
                    assert rounded <= p + slack*(p > exterior)
                    assert all(v.bit_count() <= cap and (v & ~out).bit_count() <= rounded
                               for v in merged)
                    stats['roundings'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    stats = Counter()
    many(stats)
    blocks(stats)
    print(dict(sorted(stats.items())))
